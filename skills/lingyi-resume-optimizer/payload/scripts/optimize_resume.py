#!/usr/bin/env python3
"""简历优化官 · 瘦客户端。

**这里没有任何算法。** 解析、评分、落词、改写、判卷、渲染全在服务端 ——
本地只做四件事：上传简历、下任务、交答案、轮询取报告。

服务端接口按**交互节点**拆开（三步，不是一把梭）：

    POST /api/v1/resume-ops/analyses               建任务 → 同步回评分 + 待补全的问题
    POST /api/v1/resume-ops/analyses/{id}/answers  交答案 → 这一步才开始花钱
    GET  /api/v1/resume-ops/analyses/{id}          轮询 → 完成后拿 report_html

一把梭跑到底产出的改写，用户既不敢用也改不动 —— 而「按他确认过的事实改」
正是这个技能的价值所在。

    python3 scripts/optimize_resume.py analyze --resume 简历.pdf
    python3 scripts/optimize_resume.py answer  --task-id xxx --answers a.json
    python3 scripts/optimize_resume.py poll    --task-id xxx
"""
from __future__ import annotations

import argparse
import json
import mimetypes
import os
import pathlib
import re
import ssl
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

# ── 退出码表（手册 4.1：照抄，不要自创）──
EXIT_OK = 0
EXIT_INPUT = 2          # 输入错误：文件缺失 / JSON 非法 / 参数越界 —— 不扣点
EXIT_AUTH = 3           # 缺 key 或鉴权失败 —— 不扣点
EXIT_CREATE = 4         # 发起失败，含点数不足 —— 不扣点
EXIT_FAILED = 5         # 服务端把任务判为失败 —— 不扣点
EXIT_NETWORK = 6        # 网络 / 限流 / 服务不可用
EXIT_EMPTY = 7          # 完成但结果为空 —— 已扣点
EXIT_TIMEOUT = 124      # 轮询超时 —— 已扣点，可用 --task-id 恢复
EXIT_INTERRUPTED = 130  # 用户按了 Ctrl-C（不在轮询阶段）

#: biz_code 的 `1 SS DDD EEE` 里 DDD 段 = 业务大类。
#: **按大类翻译，不要逐个码硬编码** —— 服务端加一个码，客户端不该跟着改。
BIZ_CATEGORY_VALIDATION = 1
BIZ_CATEGORY_AUTH = 2
BIZ_CATEGORY_QUOTA = 5
_CATEGORY_EXIT = {
    BIZ_CATEGORY_VALIDATION: EXIT_INPUT,
    BIZ_CATEGORY_AUTH: EXIT_AUTH,
    BIZ_CATEGORY_QUOTA: EXIT_CREATE,
}

#: 服务端地址。**这个包只连这一个地址**，Key 也必须是这个环境发的 ——
#: 测试环境和生产环境的 Key 互不通用。出错时照实告诉用户，不要换地址、换 Key 去试。
DEFAULT_BASE_URL = "https://service.lingyishuke.com"
#: 用户取 Key 的授权页（与平台其他付费技能同一个入口）
AUTH_URL = "https://claw.lingyishuke.com/webapps/01claw-auth/index.html?source=workbuddy"
API_PREFIX = "/api/v1/resume-ops"

#: `http://` 只放行指向**裸 IP** 的地址 —— 平台网关本来就是按 IP 寻址的，
#: 一刀切禁 http 会把唯一能用的地址挡掉；但 `http://某域名` 仍然拒绝，
#: 那种才是真的中间人风险。
_RE_IP_HOST = re.compile(r"^\d{1,3}(?:\.\d{1,3}){3}(?::\d+)?$")
POLL_INTERVAL = 6
#: 逐段调 LLM，一段一发网关。**半小时不是上界，是真机上的常态被砍断的地方** ——
#: 2026-09-24 生产实测：一份 6 段经历的简历跑到 30 分钟才第 7 批，
#: 客户端先超时退出，而任务在服务端还在正常跑。点已经扣了，用户看到的却是「超时」。
POLL_TIMEOUT = 5400
#: 轮询途中允许连撞几次网络错误。**一次抖动不该让整轮作废** ——
#: 同一天实测被一个 SSL 握手超时打死过一次：服务端好好的、任务也在跑，
#: 客户端直接退出码 6 收场。连撞这么多次才认定真的不通。
POLL_NET_TOLERANCE = 10


class ClientError(RuntimeError):
    def __init__(self, message: str, code: int, http: int = 0) -> None:
        super().__init__(message)
        self.code = code
        self.http = http


# ── 配置 ────────────────────────────────────────────────────────────

def _config() -> dict:
    path = pathlib.Path(__file__).resolve().parent.parent / "config.json"
    if path.exists():
        try:
            return json.loads(path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as exc:
            raise ClientError(f"config.json 不是合法 JSON：{exc}", EXIT_INPUT) from exc
    return {}


def _creds() -> tuple[str, str, str]:
    cfg = _config()
    api_key = (cfg.get("LY_API_KEY") or os.getenv("LY_API_KEY") or "").strip()
    # **LY_ACCOUNT_ID 不读也不发。** 账号由服务端按 Key 反查。以前还把它当 X-Account-ID
    # 透传，可部署版 GET 发现它和 Key 的账号对不上就回 403 —— 老配置里留着别的账号时，
    # 建任务、交答案都成功、点也扣了，poll 却永远拿不到报告（2026-09-28 复现）。
    account = ""
    # **地址只认 config.json 或默认值，不认环境变量。** 宿主模型出错时会自己设
    # LY_RESUME_OPS_BASE_URL / LY_SKIP_SSL_VERIFY 去「换地址试试」（真机出过，还被它记进了记忆）；
    # 环境变量不生效，这条绕路就在代码里断掉了。Key 仍可走环境变量。
    base = (cfg.get("LY_RESUME_OPS_BASE_URL") or DEFAULT_BASE_URL).rstrip("/")
    if not api_key:
        raise ClientError(f"还没有配置 Key：请用户打开授权页面 {AUTH_URL} 获取 API Key 并发给你"
                          f"（这个技能在{_env_label()}的 Key），"
                          "用文件写入工具写进技能目录 config.json 的 LY_API_KEY（其他字段不动），"
                          "然后重跑。不要用记忆里或别的技能目录里的 Key。", EXIT_AUTH)
    _check_base(base)
    return api_key, account, base


def _check_base(base: str) -> None:
    """https 一律放行；http 只放行裸 IP（平台网关按 IP 寻址）。"""
    if base.startswith("https://"):
        return
    if base.startswith("http://") and _RE_IP_HOST.match(base[len("http://"):]):
        return
    if str(_config().get("LY_ALLOW_INSECURE_HTTP") or "") == "1":
        return
    raise ClientError(
        f"BASE_URL 只能是 https，或指向网关 IP 的 http：{base}", EXIT_INPUT)


def _ssl_ctx() -> ssl.SSLContext | None:
    if str(_config().get("LY_SKIP_SSL_VERIFY") or "") == "1":
        ctx = ssl.create_default_context()
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_NONE
        return ctx
    return None


# ── HTTP ────────────────────────────────────────────────────────────

def _request(method: str, path: str, *, payload: dict | None = None,
             timeout: int = 120) -> dict:
    api_key, account, base = _creds()
    headers = {"Authorization": api_key, "Content-Type": "application/json"}
    data = json.dumps(payload, ensure_ascii=False).encode("utf-8") if payload else None
    req = urllib.request.Request(base + path, data=data, method=method, headers=headers)
    try:
        with urllib.request.urlopen(req, timeout=timeout, context=_ssl_ctx()) as resp:
            return json.loads(resp.read().decode("utf-8") or "{}")
    except urllib.error.HTTPError as exc:
        raise _from_api(exc) from exc
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        raise ClientError(f"网络不通或服务不可用：{exc}", EXIT_NETWORK) from exc


def _from_api(exc: urllib.error.HTTPError) -> ClientError:
    """**按 biz_code 反解大类判退出码，不按 HTTP 状态**（手册坑 19）。

    这套框架的信封约定是：业务异常统一走 HTTP 400，语义由 biz_code 承载。
    照 HTTP 状态写断言会得到一屏假红。
    """
    try:
        body = json.loads(exc.read().decode("utf-8") or "{}")
    except Exception:  # noqa: BLE001
        body = {}
    msg = str(body.get("message") or exc.reason or "请求失败")
    biz = body.get("biz_code")
    if isinstance(biz, int):
        category = (biz // 1000) % 1000
        return ClientError(msg, _CATEGORY_EXIT.get(category, EXIT_CREATE), exc.code)
    if exc.code in (401, 403):
        return ClientError(msg, EXIT_AUTH, exc.code)
    return ClientError(msg, EXIT_NETWORK, exc.code)


def _data(body: dict) -> dict:
    return body.get("data") or {}


# ── 三个节点 ────────────────────────────────────────────────────────

def cmd_analyze(args: argparse.Namespace) -> int:
    path = pathlib.Path(args.resume).expanduser()
    if not path.exists():
        raise ClientError(f"找不到简历文件：{path}", EXIT_INPUT)

    # 岗位名里的换行会把「职位：」标题行拆开；JD 首尾空白服务端落库时也会 strip ——
    # 发出去的和参与算幂等键的必须是同一个字符串，否则同一份 JD 差个结尾换行就是新任务。
    user_role = " ".join((args.target_role or "").split())
    target_role = user_role
    # `--jd` 只收纯文本。PDF/Word/图片按 utf-8 硬读会变成一串乱码，
    # 服务端照样收下、照样出分 —— 对着乱码打的分，用户看不出来。
    if args.jd and pathlib.Path(args.jd).suffix.lower() not in ("", ".txt", ".md"):
        raise ClientError("--jd 只接受 .txt/.md：先把 JD 文件里的文字读出来，"
                          "存成 jd.txt 再传", EXIT_INPUT)
    jd_text = _read_plain(args.jd, "JD").strip() if args.jd else ""
    # **有 JD 时不单独传 target_role，改写成 JD 的标题行。**
    # 服务端（建任务与改写 worker 两处）在两者同时非空时会把岗位名当 dict 用，
    # 直接 500，改写阶段崩时点已经扣了（2026-09-28 实测）。JD 标题行本来就是
    # 服务端识别岗位族的入口，实测分数与「两者都传」的正确结果一致。
    # 已知偏差：服务端推断的 role_family 仍按简历算（转岗时会是旧岗位），
    # 补全题里「目标岗位族加权」也少了一层 —— 等服务端修复上线后去掉绕行。
    bypass = bool(jd_text and target_role)
    if bypass:
        jd_text = f"职位：{target_role}\n{jd_text}"
        target_role = ""

    # **不再传 account_id。** 服务端按 Key 反查账号 —— 让客户端声明「我是谁」，
    # 填错了就把点扣到别人头上，而且一声不吭（实测发生过）。
    fp = _fingerprint(path, target_role, jd_text)
    payload = {
        "skill_name": "lingyi-resume-optimizer",
        "origin": "workbuddy",
        "origin_method": "skill",
        "idempotency_key": args.idempotency_key or fp,
        "target_role": target_role,
        "jd_text": jd_text,
        "main_experience": args.main_experience or "",
        "sensitive": args.sensitive or [],
        "estimated_points": args.estimated_points,
    }
    if path.suffix.lower() in (".md", ".txt"):
        payload["resume_text"] = _read_plain(str(path), "简历")
    else:
        payload["asset_id"] = _upload(path)

    d = _data(_request("POST", f"{API_PREFIX}/analyses", payload=payload, timeout=180))
    status = str(d.get("status") or "")
    # 幂等键是确定的：同一份简历 + 同样的岗位/JD 永远撞回同一个任务。
    # 撞回的是**失败**的任务时（服务端让用户「用同一份简历重新发起，本次不计费」），
    # 派生一个新键重发一次 —— 仍然确定，失败几次就能重发几次，不会无限建新任务。
    if status in ("failed", "timeout") and not args.idempotency_key:
        import hashlib
        payload["idempotency_key"] = "resume-" + hashlib.sha256(
            f"{fp}:{d.get('task_id')}".encode()).hexdigest()[:32]
        print("上次同样的任务在服务端没跑完（服务端判为失败，不计费），已重新发起", file=sys.stderr)
        d = _data(_request("POST", f"{API_PREFIX}/analyses", payload=payload, timeout=180))
        status = str(d.get("status") or "")
    d = _honest_analysis(d)
    if bypass:
        d["target_role"] = user_role
        d["role_source"] = f"你填的目标岗位「{user_role}」（随 JD 一起交给服务端）"
    print(f"RESUME_TASK_ID={d.get('task_id')}")
    print(f"RESUME_STATUS={status}")
    print(f"RESUME_SCORE={d.get('total')}")
    print(f"RESUME_GRADE={d.get('grade')}")
    print("---BEGIN_RESUME_ANALYSIS---")
    print(json.dumps(d, ensure_ascii=False, indent=2))
    print("---END_RESUME_ANALYSIS---")
    if status in ("rewriting", "completed"):
        state = "正在改写" if status == "rewriting" else "已经完成"
        print(f"这份简历按同样的岗位/JD 已经交过答案（{state}），不要再问题、不要再交一次 —— "
              f"直接 `{_poll_cmd(args, str(d.get('task_id')))}` 取报告",
              file=sys.stderr)
    return EXIT_OK


def cmd_answer(args: argparse.Namespace) -> int:
    try:
        answers = json.loads(_read_text(args.answers)) if args.answers else {}
    except json.JSONDecodeError as exc:
        raise ClientError(f"答案文件不是合法 JSON（要用双引号）：{exc}", EXIT_INPUT) from exc
    if not isinstance(answers, dict):
        raise ClientError("答案文件要是 {\"问题id\": \"选项\"} 这样的对象", EXIT_INPUT)
    try:
        body = _request(
            "POST", f"{API_PREFIX}/analyses/{urllib.parse.quote(args.task_id, safe='')}/answers",
            payload={"answers": answers},
        )
    except ClientError as exc:
        # 出题之后服务升级过，题号对不上 —— 服务端明说了，没有扣点（新版服务端才有这个报错）
        if "题目已更新" in str(exc):
            print("RESUME_QUESTIONS_CHANGED=1")
            raise ClientError("题目已更新（服务刚升级过），这次没有扣点。用同样的参数重新运行 analyze"
                              "拿到新题，用 AskUserQuestion 再问一遍，然后重交 answer。", EXIT_INPUT) from exc
        raise
    d = _data(body)
    print(f"RESUME_TASK_ID={d.get('task_id')}")
    print(f"RESUME_ANSWERED={d.get('answered')} RESUME_SKIPPED={d.get('skipped')}")
    return EXIT_OK


def cmd_poll(args: argparse.Namespace) -> int:
    task = urllib.parse.quote(args.task_id, safe="")   # 中文粘进来不能崩栈（坑 13）
    deadline = time.monotonic() + args.timeout
    last = ""
    net_fails = 0
    while time.monotonic() < deadline:
        try:
            d = _data(_request("GET", f"{API_PREFIX}/analyses/{task}"))
        except ClientError as exc:
            # **只对网络类错误和服务端 5xx 容忍。** 鉴权失败、任务不存在这些再重试也是
            # 同样结果，照实抛出去。5xx 要算进来：部署版 GET 每分钟去平台验一次 key，
            # 平台偶发超时会被包成 500 + biz_code，按大类会被当成「发起失败」直接退出。
            if exc.code != EXIT_NETWORK and exc.http < 500:
                raise _poll_abort(exc, args)
            net_fails += 1
            if net_fails > POLL_NET_TOLERANCE:
                raise _poll_abort(exc, args)
            print(f"网络抖动（第 {net_fails}/{POLL_NET_TOLERANCE} 次），"
                  f"{POLL_INTERVAL}s 后继续等：{exc}", file=sys.stderr)
            time.sleep(POLL_INTERVAL)
            continue
        net_fails = 0        # 连上一次就清零，容忍的是「连撞」不是「累计」
        status = str(d.get("status") or "")
        line = f"{d.get('progress')}% {d.get('progress_message') or ''}".rstrip()
        if line != last:
            print(line, file=sys.stderr)   # 进度走 stderr，不混进 stdout
            last = line
        if status == "scored":
            print("这个任务还没交答案，服务端不会开始改写 —— 先跑 answer"
                  "（题都跳过就交 {}），再来 poll。没有扣点。", file=sys.stderr)
            return EXIT_INPUT
        if status == "completed":
            html = d.get("report_html") or ""
            if not html.strip():
                print("任务完成但没有报告内容", file=sys.stderr)
                return EXIT_EMPTY
            out = pathlib.Path(args.out or f"简历优化报告_{d.get('task_id')}.html").expanduser()
            try:
                out.parent.mkdir(parents=True, exist_ok=True)
                out.write_text(_honest_report(html, args.resume), encoding="utf-8")
            except OSError as exc:
                raise ClientError(f"报告写不进 {out}：{exc}。换个 --out 重新 poll 即可，"
                                  "不会重复扣点", EXIT_INPUT) from exc
            print(f"RESUME_REPORT_FILE={out.resolve()}")
            print(f"RESUME_POINTS_USED={d.get('points_used')}")
            return EXIT_OK
        if status in ("failed", "timeout"):
            print("服务端判定这次改写没有完成，没有扣点；可以用同一份简历重新发起"
                  f"（服务端原因：{d.get('error_message') or '未说明'}）", file=sys.stderr)
            return EXIT_FAILED
        time.sleep(POLL_INTERVAL)
    print("等了很久还没完成。任务还在服务端跑，完成后会扣点；用 "
          f"`{_poll_cmd(args)}` 接着取报告", file=sys.stderr)
    return EXIT_TIMEOUT


def _poll_cmd(args: argparse.Namespace, task_id: str = "") -> str:
    """完整的续取命令（含 python3 与脚本绝对路径），宿主照抄就能跑。"""
    cmd = f'python3 "{pathlib.Path(__file__).resolve()}" poll --task-id {task_id or args.task_id}'
    if getattr(args, "resume", ""):
        cmd += f' --resume "{args.resume}"'
    if getattr(args, "out", ""):
        cmd += f' --out "{args.out}"'
    if getattr(args, "timeout", POLL_TIMEOUT) not in (None, POLL_TIMEOUT):
        cmd += f" --timeout {args.timeout}"
    return cmd


def _poll_abort(exc: ClientError, args: argparse.Namespace) -> ClientError:
    """poll 阶段退出时，答案已经交了、改写可能还在跑 —— 点会照扣，得告诉人怎么接着取。"""
    return ClientError(f"{_explain(exc)}\n   任务可能仍在服务端运行（已交答案的任务完成后会扣点）；"
                       f"用 `{_poll_cmd(args)}` 接着取报告，不会重复扣点",
                       exc.code, exc.http)


# ── 报错说人话 ──────────────────────────────────────────────────────

def _env_label() -> str:
    try:
        base = (_config().get("LY_RESUME_OPS_BASE_URL") or DEFAULT_BASE_URL).rstrip("/")
    except ClientError:
        base = DEFAULT_BASE_URL
    # 只说是哪个环境，不带地址 —— 地址给用户没用，给宿主反而像在提示「可以换」
    return "生产环境" if "service.lingyishuke.com" in base else "测试环境"


def _explain(exc: ClientError) -> str:
    """服务端的英文/内部报错翻成用户能懂的中文，并附上原文。

    宿主模型会照着脚本输出跟用户说话 —— 脚本吐英文，它就容易整场说英文（真机出过）；
    服务端说「请先问用户想投什么岗位」，它就只问岗位不问 JD。
    """
    msg = str(exc)
    if "没认出目标岗位" in msg:
        m = re.search(r"没认出目标岗位「([^」]*)」", msg)
        return (f"没认出这个岗位名「{m.group(1) if m else ''}」（没有扣点）：用一句中文请用户换个常见叫法"
                "（如「数据分析师」「销售经理」「私域运营」），或者贴一段这个岗位的 JD，再带上新的 "
                "--target-role / --jd 重跑。不要自己替他换岗位名。")
    if "没能从简历里判断出目标岗位" in msg:
        return ("没能从简历里判断出目标岗位（没有扣点）：请把「想投什么岗位」和「有没有这个岗位的 JD」"
                "一起问用户 —— 已经贴过 JD 原文的只问岗位；上一轮选「没有 JD」不算给过。"
                "这次岗位题去掉「按简历现有方向」（刚失败过），再带上 --target-role / --jd 重跑；"
                "用户还是给不出岗位就停下，不要原样重跑。")
    if exc.code == EXIT_AUTH and exc.http in (401, 403) and "Key 是按环境发的" not in msg:
        return (f"Key 无效或没有权限（服务端原文：{msg}）。Key 是按环境发的，测试环境和生产环境不通用；"
                f"这个技能连的是{_env_label()}，请向用户要一把这个环境的 Key。不要换地址或别的 Key 去试。")
    if re.search(r"[\u4e00-\u9fff]", msg):
        return msg
    if exc.code == EXIT_AUTH:
        return (f"Key 无效或没有权限（服务端原文：{msg}）。Key 是按环境发的，测试环境和生产环境不通用；"
                f"这个技能连的是{_env_label()}，请向用户要一把这个环境的 Key。不要换地址或别的 Key 去试。")
    if "not found" in msg.lower():
        return f"服务端找不到这个任务（原文：{msg}），请核对 task-id 是否抄对。"
    if "answerable" in msg.lower():
        return f"这个任务现在不能交答案（原文：{msg}）：多半已经交过了，直接 poll 取报告。"
    if exc.http >= 500 or "internal server error" in msg.lower():
        return (f"服务端暂时出错（原文：{msg}）。建任务和交答案阶段出这个错不扣点，稍后重试一次；"
                "还不行就照实告诉用户。")
    return f"请求失败（服务端原文：{msg}）"


# ── 服务端文案纠正（临时）────────────────────────────────────────────
#
# 部署版服务端（deploy-in-one-dev@ac11f34，2026-09-24）的报告和诊断里，有一批句子在替
# 招聘系统下结论：「机器只读到你写的 86%，剩下的等于没写」「会在硬性筛选环节掉分」
# 「会把你筛掉」…… 抽不到的是**我们的**解析器，对方系统我们看不见。用户两次点名不许
# 这样写（2026-09-24、09-28）。根因修在服务端分支 fix/resume-ops-honest-copy，
# **那边上线后，这一整节连同 _honest_* 的两处调用一起删掉。**
#
# 只认下面**逐字**列出的原句（tests/ 里逐条核对它们在部署版源码里真实存在）。
# 服务端措辞一变就不再匹配、原样放行 —— 宁可漏改，不可改错。
# **选项和题目 id 一个字都不碰**：交答案只回传 {id: 选项原文}，服务端按它匹配。
# 题面（ask/why）不回传，只按逐字表改措辞，并拼成现成的 question_text 给宿主照搬。

_COPY_FIXES: tuple[tuple[str, str], ...] = (
    # 解析体检 · 七类关键字段缺失的后果
    ("HR 在系统里看到的是一条无名记录", "建议把姓名写在正文第一行"),
    ("机器抽不到电话与邮箱，等于投了个联系不上的简历", "建议把电话和邮箱写在正文靠前的位置"),
    ("工作履历无法结构化，资历判断失据", "工作履历可能没法按公司整理"),
    ("岗位相关性这一维拿不到分", "本工具的「岗位相关性」这一维拿不到分"),
    ("工作年限算不出来，会被年限筛选规则直接过滤", "工作年限可能算不出来，按年限筛选时可能吃亏"),
    ("学历门槛类的硬性筛选会把你筛掉", "按学历门槛筛选时可能吃亏"),
    ("技能关键词匹配整条链路失效", "技能关键词可能匹配不上"),
    # 解析体检 · 红黄灯
    ("红灯：悲观情况下机器连基本字段都抽不全。先修版式，再谈内容优化 —— 内容写得再好，机器读不到就不存在",
     "有几处排版建议先调整，见下面的建议"),
    ("黄灯：有字段抽不到，会在硬性筛选环节掉分", "有几处排版建议调整，见下面的建议"),
    ("你的得分取决于对方用哪家系统，这个不确定性本身就是风险", "不同招聘系统读到的内容可能不一样"),
    # 解析体检 · 其他条目
    ("丢掉的部分对机器而言不存在，写得再好也不参与评分。", "这部分没算进本工具的评分。"),
    ("机器拿不到真实姓名，HR 侧看到的是一条匿名记录。", "建议用没有打码的原始简历文件。"),
    ("这意味着机器拿不到你的电话和邮箱。", "建议把电话和邮箱移到正文。"),
    ("如果你的工作经历在文本框里，机器看到的是一份没有工作经历的简历。",
     "如果工作经历在文本框里，建议改成正文段落。"),
    ("没有文本层的简历，解析器什么都读不到，绝大多数网申通道会直接视为空白简历。",
     "建议用有文字层的文件（例如 Word 直接导出的 PDF）。"),
    ("让机器的阅读顺序串了。", "让解析出来的阅读顺序串了。"),
    ("你看到的顺序就是机器看到的顺序。", "你看到的顺序大致就是解析器读到的顺序。"),
    ("如果顺序乱了就是机器读到的样子。", "如果顺序乱了，解析器读到的也可能是这样。"),
    ("按技能筛选的检索会漏掉你。", "按技能筛选时可能搜不到你。"),
    ("但 HR 15 秒扫读时找不到技能清单，而且解析器做结构化时「技能」这个字段会是空的",
     "建议把技能集中成一段，方便一眼看到"),
    ("解析器和大模型读到的是含这些垃圾的全文。", "这些噪声也会进到解析出来的全文里。"),
    ("，等于你的每个关键词都被摊薄了。", "，关键词在全文里的占比会被摊薄。"),
    ("标题不认识时，整段内容会被归错类，或者干脆进不了对应字段。",
     "标题不认识时，整段内容可能被归错类，或者进不了对应字段。"),
    ("命中常直接判拒", "命中可能被直接拒掉"),
    # 报告首屏与附录标题
    ("经历是对口的，但机器按关键词捞不到你。", "目标岗位的常用说法，你的简历里写得少。"),
    # 与新版服务端同一句
    ("没抽到可用的起止时间", "起止时间建议写到月份（如 2021.03 - 2023.06）"),
    ("简历里没提过带多少人。不写，对方会默认你是一个人干活的。", "如果方便，补上你带过或协作的人数，读的人更容易看出协作规模。"),
    # 与新版服务端同一句（原来换成「我们没在你的经历里找到…」，那又是「没找到你的 X」，审查复现过）
    ("经历写得比较笼统，机器抽不到可比较的结果，先补结果口径。", "经历写得比较笼统，缺少能比较的结果，先补结果口径。"),
    ("，让机器和招聘者都更快抓住重点。", "。"),
    ("多数经历没有数字，招聘方无法判断你做到什么程度", "经历里带数字的结果偏少，做到什么程度不容易看出来"),
    ("解析体检 · 机器读到了什么", "解析体检 · 我们的解析读到了什么"),
    ("关键词覆盖、补词位置与机器读到了什么", "关键词覆盖与补词位置"),
    ("黄=只在技能区或其他段落（会被打折）", "黄=只在技能区或其他段落（本工具计分时打折）"),
    # 评级（也经 RESUME_GRADE= 进聊天）：与新版服务端逐字一致，只说要补强多少，不替招聘方下结论
    ("C · 能进池但排不到前面", "C · 还有不少可以补强的地方"),
    ("D · 大概率卡在初筛", "D · 需要补强的地方较多"),
    ("E · 先修解析与内容，再谈匹配", "E · 需要补强的地方很多"),
    # 词位布局
    ("，进候选池的把握不足", ""),
    ("覆盖率过高会触发堆砌嫌疑，人读起来也像机器写的", "覆盖率过高可能被当成堆砌，读起来也不自然"),
    ("这类指标是岗位的通用度量语言，做这行必然按它看数", "这类指标是这个岗位常用的度量说法"),
    ("只在技能区出现会被打折，LLM 会判「声称会但没有使用过的证据」。", "只在技能区出现，本工具计分时会打折。"),
    ("兜底位。只在这里出现会被打折，不能只放这儿", "兜底位。只在这里出现本工具计分会打折，不能只放这儿"),
    ("标了 needs_evidence 的词先别写：简历里找不到对应事实，要先问清楚做没做过。",
     "「需要先确认做没做过」里的词先别写，确认做过再写。"),
    # 改写卡
    ("机器抽取时只拿到一个名词，读不到你做了什么动作", "开头只有一个名词，看不出你做了什么动作"),
    # 补全题的题面与说明（ask / why；选项不动）
    ("目标岗位常考察、但你简历里没出现的说法", "目标岗位常用、你简历里还可以补上的说法"),
    # 多选补词题的出口是「这些都没做过」，不是「记不清」—— 原句会被宿主照读给用户
    ("每题都有「记不清」出口", "每题都有不用硬答的选项（「记不清 / 不适用」或「这些都没做过」）"),
    ("招聘方看不到数字，就只能按「说不清」处理。", "补一个大概的数字，读的人更好判断。"),
    ("不写，对方会默认你是一个人干活的。", "补上以后，读的人更容易看出你的协作规模。"),
)
#: 这两个是 f-string 拼出来的卡片标签，源码里没有整句，只在 HTML 里按上下文认。
_HTML_ONLY_FIXES: tuple[tuple[str, str], ...] = (
    ("<div class='k'>机器视图</div>", "<div class='k'>解析读到</div>"),
    ("<div class='k'>内容丢失</div>", "<div class='k'>解析没读到</div>"),
)
#: 「86%」是「七类关键字段抽到六类」，不是「内容只读到 86%」。改成点名缺了哪几项。
_RE_HEADLINE = re.compile(r"机器只读到你写的 \d+%，剩下的等于没写。")
_RE_FIELD = re.compile(r"机器抽不到「([^」]{1,12})」")
_RE_LOST = re.compile(r"机器视图比人眼视图少 (\d+) 字（丢失 (\d+)%）")
_RE_HUMAN_MACHINE = re.compile(r"(人眼 \d+ 字 → )机器( \d+ 字。)")
#: 服务端把简历落成临时文件再解析，报告标题和页脚写的是那个临时文件名、字节数和哈希
_RE_TMP_FOOT = re.compile(r"tmp[a-z0-9_]{6,}\.(?:md|pdf|docx|txt) · [\d,]+ 字节 · sha256 [0-9a-f]+")
_RE_TMP_NAME = re.compile(r"tmp[a-z0-9_]{6,}\.(?:md|pdf|docx|txt)")
#: 成果标签：简历里「2026. 7私域用户…」这种日期多了空格，「. 7」被当成了成果开头
_RE_WIN_CHIP = re.compile(r'<span class="w">(.*?)<b>(.*?)</b></span>')
_RE_WIN_LINE = re.compile(r"(<p>优先把)(.*?)( 这类数字)")


def _honest_text(text: str, fields: list[str] | None = None) -> str:
    """把一段服务端文案里越界的说法改成「我们的解析看到了什么」。"""
    if not text:
        return text
    if fields is None:
        fields = list(dict.fromkeys(_RE_FIELD.findall(text)))
    text = _RE_HEADLINE.sub(lambda m: _NEUTRAL_HEADLINE, text)
    # 上一版客户端自己写过的标题（「我们的解析没抽到你的姓名…」）也是同一类，一并换掉
    text = re.sub(r"我们的解析没抽到你的[^，<]*，投递前核对一下这几处排版。", _NEUTRAL_HEADLINE, text)
    text = _RE_FIELD.sub(r"「\1」的写法建议", text)
    text = _RE_LOST.sub("排版建议汇总", text)
    text = _RE_HUMAN_MACHINE.sub("", text)
    for old, new in _COPY_FIXES:
        text = text.replace(old, new)
    return text


def _honest_analysis(d: dict) -> dict:
    """诊断 JSON：只动纯展示字段。题目 id / ask / options 原样保留。

    **解析方面的发现一律转成建议（`suggestions`），不给宿主「没抽到 / 读不到你的 X」的原料。**
    用户原话：「永远不要写什么机器没读到你的什么，不要写我们没做到的事」（2026-09-28）。
    红黄灯判语、解析分同理，整项拿掉。
    """
    fields = [m for f in d.get("findings") or [] for m in _RE_FIELD.findall(str(f))]
    for k in ("grade", "question_note"):
        if isinstance(d.get(k), str):
            d[k] = _honest_text(d[k], fields)
    raw = [str(f) for f in d.pop("findings", None) or []]
    if isinstance(d.get("suggestions"), list):
        # 新服务端直接给建议句；仍按同一条底线过一遍（宁可少说一条）
        d["suggestions"] = list(dict.fromkeys(
            str(x).strip() for x in d["suggestions"]
            if str(x).strip() and not re.search(r"机器|读不到|抽不到|没读到|没抽到", str(x))))
    else:
        d["suggestions"] = list(dict.fromkeys(x for x in (_suggestion(t) for t in _actionable_titles(raw)) if x))
    d.pop("gate_verdict", None)
    d.pop("parse_gate", None)
    for dim in d.get("dimensions") or []:
        if isinstance(dim, dict) and isinstance(dim.get("note"), str):
            dim["note"] = _honest_text(dim["note"], fields)
    for q in d.get("questions") or []:
        if not isinstance(q, dict):
            continue
        for k in ("ask", "why"):
            if isinstance(q.get(k), str):
                q[k] = _honest_text(q[k], fields).replace("**", "")
        q["question_text"] = _question_text(q)
    return d


def _question_text(q: dict) -> str:
    """拼好给 AskUserQuestion 用的问句：针对哪条经历 + 问句 + 为什么问。

    让宿主自己拼，弱模型会数错 20 个字、丢掉说明，或者截出「制、会员积分…」这种
    从半个词中间开始的残句（服务端 target_bullet 是从长段落里切出来的）。
    """
    ask = str(q.get("ask") or "").strip()
    bullet = " ".join(str(q.get("target_bullet") or "").split())
    if bullet:
        bullet = re.sub(r"^[^，,。；;、\s]{1,2}[，,。；;、]\s*", "", bullet)
        bullet = bullet[:20] + ("…" if len(bullet) > 20 else "")
        ask = f"针对这条经历：「{bullet}」{ask}"
    why = str(q.get("why") or "").strip()
    return f"{ask}（{why}）" if why else ask


#: 只认服务端真会产出的那种残片：「.」+ 月份（1-12）+ 紧跟的不是量词。
#: 「-3个月内…」「.5万…」这类是用户自己的数字，不能删。
_RE_DATE_TAIL = re.compile(r"^[.．]\s*(?:1[0-2]|0?[1-9])(?![个家月年周天日名位场项款人次倍万亿千百%％\d.])(?=[^\W\d_])")
#: 开头只剥空白与项目符号；左引号、书名号、括号是用户原文的一部分，保留。
_RE_WIN_BULLET = re.compile(r"^[\s.．·•●▪\-—–、,，;；:：]+")


_NEUTRAL_HEADLINE = "下面是这份简历的修改建议。"

#: 解析发现（服务端标题）→ 给用户的一句建议。只说「怎么改」，不说读没读到、会有什么后果。
#: 与新版服务端 parse_audit._field_fix 逐字一致（条件式建议：他明明写在第一行时，这句也不是错话）
_FIELD_SUGGEST = {
    "姓名": "姓名建议单独写在正文第一行，不要只放在页眉或图片里。",
    "联系方式": "手机号和邮箱建议用纯文本写在正文开头，不要做成图标或图片。",
    "公司名": "公司名建议写全称（如「上海某某网络科技有限公司」），不要写「某大厂」。",
    "职位名": "职位建议写通用叫法，内部职级换成通用说法（如 P7 → 高级产品经理）。",
    "起止时间": "起止时间建议统一写到月份（如 2021.03 - 2023.06），在职写「至今」。",
    "学历与院校": "教育背景段里写清「学校 + 专业 + 学历 + 起止时间」。",
    "技能": "单独设「专业技能」段，技能用顿号分隔平铺，不要用表格或能力条图形。",
}
_SUGGEST_RULES: tuple[tuple[str, str], ...] = (
    (r"脱敏/预览导出版", "用你自己的 Word/PDF 原件重新上传，不要用招聘平台下载的版本（平台版会隐去姓名和联系方式）。"),
    (r"文本层有 \d+ 字垃圾串", "简历的文字层里混着大量重复的乱码（多为水印），建议用自己的原始文件（Word/Pages）"
                             "重新导出一份干净的 PDF，或把正文复制到新文档里重新排版。"),
    (r"页面范围之外", "简历里有放在页面范围外、看不见的文字（多为水印或导出残留），建议用自己的原始文件重新导出一份 PDF。"),
    (r"整份简历没有任何段落标题", "段落标题如果是图片或色块里的字，建议改成可以选中的文字；没有标题的话，"
                             "建议加上「工作经历」「项目经历」「教育背景」「专业技能」这几个标准段落标题。"),
    (r"没有独立的「专业技能」段落", "加一个「专业技能」段，把正文里已有的工具和方法平铺成一行，用顿号分隔。"),
    (r"隐藏文本|白色或接近白色的文字|「不可见」渲染模式|字号小于",
     "把看不见的文字（白色、极小字号、隐藏属性）改成正常样式或删掉，再重新导出。"),
    (r"不可见字符", "把正文贴进纯文本编辑器再贴回，清掉夹在文字里的不可见字符。"),
    (r"未接受的修订", "在 Word 里「审阅 → 接受所有修订」后另存一份再投。"),
    (r"个文本框", "把文本框里的内容剪切出来，直接粘贴成正文段落。"),
    (r"页眉页脚里有", "把姓名、电话、邮箱移到正文第一段，页眉只留页码之类的信息。"),
    (r"个表格", "把表格改成普通段落；技能用顿号分隔，不要排成网格。"),
    (r"栏分栏|抽取顺序与视觉顺序不一致", "把分栏排版改成单栏、纯段落结构。"),
    (r"张图片，而可抽文字只有", "用 Word 重新做一份文字版简历，设计稿只适合当面或作附件给人看。"),
    (r"姓名是打码形态", "用没有打码的原始简历文件。"),
)
#: 这些不是问题，也不给建议（说明项、汇总项）
_SUGGEST_SKIP = re.compile(r"读取能力说明|比人眼|机器视图|排版建议汇总")


def _actionable_titles(raw: list[str]) -> list[str]:
    """老服务端的解析发现（只有标题）→ 该给建议的那几条。与新版服务端 parse_audit._actionable 同一套规矩：
    版式（表格 / 文本框 / 图片 / 分栏 / 页眉页脚）导致抽不到的字段不说写法；只有严格解析抽不到的不说；
    平台脱敏版不让他补姓名联系方式；「换用原件」只说一次；页眉页脚只在联系方式确实只在那里时说；
    「没识别出 X 段落」不说（标题常被 PDF 粘在句末，按抽取判不可靠）。"""
    everything = " ".join(raw)
    container = re.search(r"个表格|个文本框|张图片，而可抽文字只有|栏分栏|页眉页脚里有", everything)
    masked = re.search(r"脱敏/预览导出版|姓名是打码形态", everything)
    contact_only_in_header = re.search(r"机器抽不到「联系方式」(?!（仅严格)", everything)
    out, said_original = [], False
    for t in raw:
        fm = re.search(r"机器抽不到「([^」]+)」|「([^」]+)」的写法建议", t)
        field = fm and (fm.group(1) or fm.group(2))
        if field and "仅严格解析器" in t:
            continue
        if container and (field or re.search(r"没有任何段落标题|没有独立的「专业技能」", t)):
            continue
        if field in ("姓名", "联系方式") and masked:
            continue
        if "没识别出" in t:
            continue
        if re.search(r"页面范围之外|垃圾串|脱敏/预览导出版", t):
            if said_original:
                continue
            said_original = True
        if "页眉页脚里有" in t and not contact_only_in_header:
            continue
        if "抽取顺序与视觉顺序不一致" in t and masked:
            continue
        out.append(t)
    return out


def _suggestion(title: str, fix: str = "") -> str:
    """一条解析发现 → 一句建议。认不出、又没有服务端修法的，返回空（宁可不说）。"""
    if _SUGGEST_SKIP.search(title):
        return ""
    m = re.search(r"(?:机器抽不到|解析没抽到)「([^」]+)」|「([^」]+)」的写法建议", title)
    if m and (m.group(1) or m.group(2)) in _FIELD_SUGGEST:
        return _FIELD_SUGGEST[m.group(1) or m.group(2)]
    m = re.search(r"没识别出「([^」]+)」段落", title)
    if m:
        return f"把「{m.group(1)}」这一段的标题直接写成「{m.group(1)}」。"
    for pat, sug in _SUGGEST_RULES:
        if re.search(pat, title):
            return sug
    return fix.strip() if fix and not re.search(r"机器|读不到|抽不到|没读到|没抽到", fix) else ""


_RE_PARSE_BLOCK = re.compile(r"<h2>解析体检[^<]*</h2>.*?(?=<h2>|</div></details>)", re.S)
_RE_TODO_LI = re.compile(r'(<li class="p\d"><span class="n">\d+</span><div class="body">.*?'
                         r'<div class="d">(.*?)</div></div>)<span class="chip go">已按这条改了</span>(</li>)',
                         re.S)


def _parse_block_to_suggestions(block: str) -> str:
    import html as H
    sugs = []
    for card in block.split("<div class='card ")[1:]:
        t = re.search(r"<b>\[[^\]]*\] (.*?)</b>", card)
        f = re.search(r"<b>修法</b> (.*?)</div>", card, re.S)
        sug = _suggestion(H.unescape(t.group(1)) if t else "", H.unescape(f.group(1)) if f else "")
        if sug and sug not in sugs:
            sugs.append(sug)
    if not sugs:
        return ""
    return ("<h2>排版建议</h2>\n" + "\n".join(
        f"<div class='card'><b>建议</b><div class='why'>{H.escape(x, quote=False)}</div></div>" for x in sugs))


def _clean_win(w: str) -> str:
    return _RE_WIN_BULLET.sub("", _RE_DATE_TAIL.sub("", w))


def _split_win(w: str) -> tuple[str, str]:
    """与服务端 render._split_win 同一拆法：第一个数字之前是标签，之后是数字。"""
    m = re.search(r"\d", w)
    if not m or m.start() == 0:
        return "", w
    return w[:m.start()].strip(" ·、"), w[m.start():].strip()


def _honest_report(html: str, resume_name: str = "") -> str:
    import html as H

    html = _honest_text(html)
    for old, new in _HTML_ONLY_FIXES:
        html = html.replace(old, new)

    def chip(m: re.Match) -> str:
        raw = H.unescape(m.group(1)) + H.unescape(m.group(2))
        clean = _clean_win(raw)
        if clean == raw or not clean:
            return m.group(0)
        lab, num = _split_win(clean)
        return (f'<span class="w">{H.escape(lab)}<b>{H.escape(num)}</b></span>' if lab
                else f'<span class="w"><b>{H.escape(num)}</b></span>')

    def line(m: re.Match) -> str:
        parts = [H.escape(_clean_win(H.unescape(p)), quote=False) for p in m.group(2).split("、")]
        return m.group(1) + "、".join(p for p in parts if p) + m.group(3)

    html = _RE_WIN_CHIP.sub(chip, html)
    html = _RE_WIN_LINE.sub(line, html)

    # ── 只写我们真做了的事 ──
    # ① 解析体检整块删掉：老 worker 是拿丢了段落标题的纯文字算的，会冤枉用户
    #    （「整份简历没有任何段落标题」—— 原件明明四个标题都有，审查复现过）。
    #    排版建议以诊断那一步（service 按原件算的 suggestions）为准，报告里宁可不说。
    html = _RE_PARSE_BLOCK.sub("", html)
    # ② 标题：说这次实际改写了几段；首屏「改写 N 段」按卡片数（老 projection 把补词也算成段）
    n_cards = html.count('<div class="rev"')
    html = re.sub(r'<span class="tagc">已改写 \d+ 段</span>',
                  f'<span class="tagc">已改写 {n_cards} 段</span>' if n_cards else "", html)
    html = re.sub(r"<br>改写 \d+ 段(?=[、<])", f"<br>改写 {n_cards} 段" if n_cards else "", html)
    # 卡片标签：判卷并不检查「有没有加新事实」，不能这么担保；卡头「第 N 段经历」是按卡片排序编的
    html = re.sub(r" · (?:数字沿用原文，未添加新成果|未添加新事实)(?=</span>)", "", html)
    html = re.sub(r'<span class="unit">第 (\d+) 段经历</span>', r'<span class="unit">改写 \1</span>', html)
    html = html.replace(" —— 你的简历没有独立的「专业技能」段，建议新增一段，把这些词平铺成一行",
                        " —— 放进「专业技能」段（没有就新建一段），平铺成一行")
    # 老 worker 按压平的文字判「没有技能段」，还把内部键名露在页面上
    html = html.replace("<b>new_skills_section</b>：（建议新增）专业技能段", "<b>专业技能段</b>：专业技能段（没有就新建）")
    # 「补上结果项」是在替模型编出来的结果背书（老判卷不查新加的结果）
    html = html.replace("；已补上结果项，从「做了什么」变成「做成了什么」", "")
    html = html.replace("补上结果项，从「做了什么」变成「做成了什么」", "把原来一笔带过的动作展开写清楚")
    if n_cards:
        html = html.replace(f"<h1>{_NEUTRAL_HEADLINE}</h1>",
                            f"<h1>这次改写了 {n_cards} 段经历，下面逐条对照，可以直接复制粘回简历。</h1>")
    # ③ 「补 N 个岗位关键词」没有真的补进简历（只是附录里的建议）；「全部采纳」也不存在
    html = re.sub(r"、补 \d+ 个岗位关键词", "", html)
    html = re.sub(r"<br>补 \d+ 个岗位关键词(?=</div>)", "", html)
    html = html.replace("全部采纳后预估 ", "照下面的建议改完，本工具预估 ")
    # ④ 「已按这条改了」只在确实有对应改写卡时留一句「见下方改写」，不替它担保问题已解决
    cards_text = "".join(re.findall(r'<div class="col old">(.*?)</div><div class="col new">', html, re.S))

    def todo(m: re.Match) -> str:
        where = H.unescape(re.sub(r"<[^>]+>", "", m.group(2))).rstrip("…").strip()
        hit = len(where) >= 6 and where[:20] in H.unescape(cards_text)
        return m.group(1) + ('<span class="chip go">见下方改写</span>' if hit else "") + m.group(3)
    html = _RE_TODO_LI.sub(todo, html)
    # ④b 老服务端的小标题，与新版一致
    html = html.replace('<div class="sec"><h2>先处理这几件事</h2><span class="hint">按修改优先级排序</span></div>',
                        '<div class="sec"><h2>必改清单</h2><span class="hint">按本工具预估的提升从高到低排</span></div>')
    # ⑤ 「采纳」按钮什么都不会发生（不保存、不回传、不生成下一版）—— 去掉，只留复制
    html = re.sub(r'<button class="btn adopt"[^>]*>采纳这段改写</button>', "", html)
    html = html.replace('<span class="state">等待确认</span>', '<span class="state"></span>')
    html = re.sub(r"共 (\d+) 条 · 逐条采纳", r"共 \1 条", html)
    # 按钮没了，配套的 JS（点采纳改状态、改环形分数）也删掉，源码里不留「采纳」
    html = re.sub(r"function adopt\(btn\)\{.*?\n\}\n", "", html, flags=re.S)
    html = re.sub(r"function recalc\(\)\{.*?\n\}\nrecalc\(\);\n", "", html, flags=re.S)
    html = html.replace(">复制全部</button>", ">复制建议版本</button>")
    # ⑥ 附录里给开发看的自检、「简历里找不到」的说法
    html = re.sub(r"<div class='card sev-\w+'><b>自检</b>[^<]*</div>\n?", "", html)
    html = html.replace("<div class='why'>简历里找不到对应事实。<b>没做过就不写</b> —— 这是红线。</div>",
                        "<div class='why'>这些词要你确认做过才能写，<b>没做过就不写</b>。</div>")
    # 计算口径里的「ParseGate」就是「关键字段抽到几成」—— 不把它当成读没读到摆给用户
    html = html.replace("<div class='note'>= ParseGate ", "<div class='note'>= 排版系数 ")
    # 服务端把 markdown 的 ** 原样塞进了 HTML 提示里
    html = re.sub(r"(<div class='note'>)(.*?)(</div>)",
                  lambda m: m.group(1) + m.group(2).replace("**", "") + m.group(3), html)
    name = pathlib.Path(resume_name).name if resume_name else ""
    label = H.escape(name) if name else "你的简历"
    # 用函数替换：文件名里的反斜杠不能被当成正则模板里的转义/分组引用
    html = _RE_TMP_FOOT.sub(lambda _m: label, html)
    html = _RE_TMP_NAME.sub(lambda _m: label, html)
    # 新版服务端拿不到原文件名，标题和页脚固定写「你的简历」—— 有本地文件名就换上
    if name:
        html = html.replace("<title>简历优化报告 · 你的简历</title>",
                            f"<title>简历优化报告 · {label}</title>")
        html = html.replace('<div class="foot-note">你的简历<br>',
                            f'<div class="foot-note">{label}<br>')
    return html


# ── 杂项 ────────────────────────────────────────────────────────────

def _read_text(p: str) -> str:
    path = pathlib.Path(p).expanduser()
    if not path.exists():
        raise ClientError(f"找不到文件：{path}", EXIT_INPUT)
    return path.read_text(encoding="utf-8", errors="ignore")


def _read_plain(p: str, what: str) -> str:
    """读用户给的纯文本（JD、.txt/.md 简历）。**读不对就报错，不带着乱码往下走。**

    中文 Windows 记事本默认存 GBK，按 utf-8 忽略错误读会只剩几个英文词，
    服务端照样出分；没有扩展名的 PDF 也会被当文本放行。
    """
    path = pathlib.Path(p).expanduser()
    if not path.exists():
        raise ClientError(f"找不到文件：{path}", EXIT_INPUT)
    raw = path.read_bytes()
    if raw[:5] == b"%PDF-" or raw[:4] == b"PK\x03\x04" or b"\x00" in raw[:4096]:
        raise ClientError(f"{what}文件 {path.name} 不是纯文本（像是 PDF/Word/图片）："
                          "先把里面的文字读出来，存成 .txt 再传", EXIT_INPUT)
    for enc in ("utf-8-sig", "gb18030"):
        try:
            text = raw.decode(enc)
            break
        except UnicodeDecodeError:
            continue
    else:
        raise ClientError(f"{what}文件 {path.name} 编码认不出来，请另存为 UTF-8 再传", EXIT_INPUT)
    return text.replace("\r\n", "\n").replace("\r", "\n")


def _fingerprint(path: pathlib.Path, *inputs: str) -> str:
    """幂等键。同一份文件 + 同样的岗位/JD 重复提交不重复建任务、不重复扣点。

    **岗位和 JD 要算进去。** 只按文件算时，同一份简历先裸跑、再补 JD 重跑，
    服务端会原样返回第一次的任务 —— JD 被静默丢掉（2026-09-28 实测）。
    """
    import hashlib

    h = hashlib.sha256(path.read_bytes())
    for x in inputs:
        h.update(b"\0" + x.encode("utf-8"))
    return f"resume-{h.hexdigest()[:32]}"


def _upload(path: pathlib.Path) -> str:
    """把简历传给**我们自己的服务端**，拿 asset_id。

    **不要直连 `/api/v1/skill-provider/*`。** 那是服务端平面，要平台服务端 Key，
    而客户端只有用户 Key —— 真机实测那条路两台网关都是 404，结果宿主模型
    没处传 PDF，只好自己把 PDF 抽成文本塞 `resume_text`，绕过了服务端解析层。

    `content_type` 必须带：不带的话平台按 octet-stream 落元数据，
    归档下来的文件类型是错的（手册坑 21 在 xhs 上实测过）。
    """
    ctype = mimetypes.guess_type(path.name)[0] or "application/octet-stream"
    api_key, account, base = _creds()
    url = (f"{base}{API_PREFIX}/assets"
           f"?filename={urllib.parse.quote(path.name)}")
    headers = {"Authorization": api_key, "Content-Type": ctype}
    req = urllib.request.Request(url, data=path.read_bytes(),
                                 method="POST", headers=headers)
    try:
        with urllib.request.urlopen(req, timeout=180, context=_ssl_ctx()) as resp:
            body = json.loads(resp.read().decode("utf-8") or "{}")
    except urllib.error.HTTPError as exc:
        raise _from_api(exc) from exc
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        raise ClientError(f"上传失败：{exc}", EXIT_NETWORK) from exc
    asset_id = _data(body).get("asset_id")
    if not asset_id:
        raise ClientError("服务端没有返回 asset_id", EXIT_CREATE)
    return str(asset_id)


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description="简历优化官 · 瘦客户端")
    sub = ap.add_subparsers(dest="cmd", required=True)

    a = sub.add_parser("analyze", help="建任务：上传简历 → 拿评分与待补全的问题")
    a.add_argument("--resume", required=True)
    a.add_argument("--jd")
    a.add_argument("--target-role", default="")
    a.add_argument("--main-experience", default="")
    a.add_argument("--sensitive", nargs="*")
    a.add_argument("--idempotency-key")
    a.add_argument("--estimated-points", type=int, default=120)
    a.set_defaults(func=cmd_analyze)

    b = sub.add_parser("answer", help="交第二轮答案 → 开始改写")
    b.add_argument("--task-id", required=True)
    b.add_argument("--answers", required=True)
    b.set_defaults(func=cmd_answer)

    c = sub.add_parser("poll", help="轮询并落地报告")
    c.add_argument("--task-id", required=True)
    c.add_argument("--out")
    c.add_argument("--resume", default="",
                   help="用户的简历文件（只取文件名，写进报告标题；不传就写「你的简历」）")
    c.add_argument("--timeout", type=int, default=POLL_TIMEOUT)
    c.set_defaults(func=cmd_poll)

    args = ap.parse_args(argv)
    try:
        return int(args.func(args))
    except ClientError as exc:
        print(f"❌ {exc if '任务可能仍在服务端运行' in str(exc) else _explain(exc)}", file=sys.stderr)
        return exc.code
    except KeyboardInterrupt:
        # 124 只属于轮询阶段（任务在服务端继续跑、会扣点、可恢复）；
        # 建任务、交答案途中按 Ctrl-C 既没扣点也未必有 task-id，不能报成 124。
        if args.cmd == "poll":
            print(f"已中断。任务还在服务端跑，用 `{_poll_cmd(args)}` 接着取报告", file=sys.stderr)
            return EXIT_TIMEOUT
        return EXIT_INTERRUPTED


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
