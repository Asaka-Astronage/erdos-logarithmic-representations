"""GE5 三点共有・上限3 の初不可端を、被覆開始 M ごとに機械で掃引する（compute/longrun の最初の掃引）。

背景（事実のみ）:
- 緩和: 0∈A、標的 s ごとに [0,s] 上の分布（行）、各原子で r(s)≤3、s≥M なら r(s)≥1。全行で三点以下の周辺を共有。
- 以前の作業（第6・7回）が整数証明書つきで出した初不可端:
  M=4→16、M=5→20、M=6〜9→24。いずれも「整数解が消える端」と一致。M≥10 は未決（第15回 REPORT の残り）。
- 判定器は第7回の conditional.py（このフォルダに同梱）（条件付き二次の分離式。各枝の双対は整数で全原子を評価済み）をそのまま使う。
  第7回では人（AI）が枝の順を選んだ。ここではそれを自動化する:
  j=1,2,… の順に「x_j=1 の枝」「x_j=0 の枝」を反証してみる。両方反証→その端で不可行。片方だけ→残りを確定リテラルにして次へ。
- 反証できなかった（未反証）は「可行」を意味しない。整数解がある端で反証が出たら判定器か自動化の誤り（健全性の警報）。

出力: tasks/M??/progress.jsonl（端ごとの結果）、tasks/M??/N??/branch_*.json（枝の証明書。第7回の flatten.py で一本の整数三次式に直せる形）。
"""
import json
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
R7 = HERE  # 第7回の判定器 conditional.py・projected_search.py を同じフォルダに置く
PY = sys.executable
sys.path.insert(0, str(HERE))
from intsearch import int_end  # noqa: E402

K = 3
KNOWN_FIRST_INFEASIBLE = {4: 16, 5: 20, 6: 24, 7: 24, 8: 24, 9: 24}   # 第6・7回、整数証明書つき
ORDER = [4, 5, 9, 10, 11, 12, 13, 14, 6, 7, 8]   # 既知の対照を先に、未知の 10〜14、残りの対照
CONTROL_AT_INT_END = {4, 5}     # 整数解のある端でも判定器を回し、反証が出ないことを確かめる（健全性の警報）
NMAX = 34                       # 原子数（端34で約370万）とメモリの上限
EXTRA = 8                       # 整数解が消えた端からこの本数先まで調べる
JMAX = 6                        # 条件付ける変数 x_1..x_JMAX
CALL_TIMEOUT = 1500             # 1枝あたりの秒数の上限


def tasks():
    return [{"id": f"M{m:02d}", "M": m} for m in ORDER]


def _load(path):
    out = []
    if path.exists():
        for line in path.read_text().splitlines():
            if line.strip():
                out.append(json.loads(line))
    return out


def _append(path, rec):
    with path.open("a") as f:
        f.write(json.dumps(rec, ensure_ascii=False) + "\n")


def _branch(M, N, j, b, fixed, wd, deadline):
    """第7回の conflict(M,N,j,b,*fixed) を別プロセスで回す。反証できたら True。"""
    tag = "_".join(map(str, (M, N, j, b, *fixed)))
    out = wd / f"branch_{tag}.json"
    if out.exists():
        return True, 0.0, "cached"
    left = max(60, min(CALL_TIMEOUT, int(deadline - time.time())))
    code = ("import sys; sys.path.insert(0, %r); from conditional import conflict; conflict(*%r)"
            % (str(R7), [M, N, j, b, *fixed]))
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1")
    t = time.time()
    with (wd / f"log_{tag}.txt").open("w") as log:
        try:
            subprocess.run([PY, "-I", "-c", code], cwd=wd, stdout=log, stderr=subprocess.STDOUT,
                           env=env, timeout=left)
            note = "done"
        except subprocess.TimeoutExpired:
            note = "timeout"
    return out.exists(), round(time.time() - t, 1), note


def refute(M, N, wd, deadline, stop):
    """端 N の緩和を反証しにいく。結果の辞書を返す。"""
    wd.mkdir(parents=True, exist_ok=True)
    fixed, calls = [], []
    for j in range(1, JMAX + 1):
        got = {}
        for b in (1, 0):
            if stop():
                return {"outcome": "stopped", "fixed": fixed, "calls": calls}
            ok, sec, note = _branch(M, N, j, b, fixed, wd, deadline)
            got[b] = ok
            calls.append({"j": j, "b": b, "refuted": ok, "sec": sec, "note": note})
        if got[1] and got[0]:
            return {"outcome": "refuted", "at_j": j, "fixed": fixed, "calls": calls}
        if got[1]:
            fixed = fixed + [-j]
        elif got[0]:
            fixed = fixed + [j]
    return {"outcome": "unrefuted", "fixed": fixed, "calls": calls}


def run_task(task, wd, deadline, stop):
    M = task["M"]
    prog = wd / "progress.jsonl"
    recs = _load(prog)
    ints = [r for r in recs if r["kind"] == "int"]
    if ints:
        ie = ints[-1]["end"]
    else:
        ie, wit, cut = int_end(K, M, NMAX + EXTRA, deadline=deadline)
        _append(prog, {"kind": "int", "end": ie, "witness": wit, "cut": cut})
    done = {r["N"]: r for r in recs if r["kind"] == "oracle" and r["outcome"] in ("refuted", "unrefuted")}
    plan = ([ie] if M in CONTROL_AT_INT_END else []) + list(range(ie + 1, min(ie + EXTRA, NMAX) + 1))
    first = None
    for N in plan:
        if N in done:
            res = done[N]
        else:
            if stop():
                return {"complete": False}
            t = time.time()
            res = refute(M, N, wd / f"N{N:02d}", deadline, stop)
            if res["outcome"] == "stopped":
                return {"complete": False}
            res = {"kind": "oracle", "N": N, **res, "sec": round(time.time() - t)}
            _append(prog, res)
        if N > ie and res["outcome"] == "refuted":
            first = N
            break                                   # 端を伸ばすと制約が増えるだけなので、以降も不可行
    return {"complete": True, "int_end": ie, "first_refuted": first}


# ---------------------------------------------------------------- 要約（AI が読むのはここだけ）
def summarize(sweep_dir):
    rows, alarms, notes = [], [], []
    firsts = {}
    for t in tasks():
        M = t["M"]
        recs = _load(Path(sweep_dir) / "tasks" / t["id"] / "progress.jsonl")
        ints = [r for r in recs if r["kind"] == "int"]
        orc = [r for r in recs if r["kind"] == "oracle"]
        if not ints:
            rows.append(f"| {M} | 未着手 | | | |")
            continue
        ie = ints[-1]["end"]
        cells, first = [], None
        for r in sorted(orc, key=lambda r: r["N"]):
            mark = {"refuted": "✗", "unrefuted": "?"}.get(r["outcome"], r["outcome"])
            cells.append(f"{r['N']}{mark}")
            if r["N"] <= ie and r["outcome"] == "refuted":
                alarms.append(f"⚠ 健全性の警報: M={M} の端 {r['N']} は整数解があるのに反証が出た（判定器か自動化の誤り）。")
            if r["N"] > ie and r["outcome"] == "refuted" and first is None:
                first = r["N"]
        known = KNOWN_FIRST_INFEASIBLE.get(M)
        if known is not None and first is not None and first != known:
            alarms.append(f"⚠ 既知と食い違い: M={M} の初反証端 {first}、既知 {known}。")
        if first is not None:
            firsts[M] = first
            if first > ie + 1:
                notes.append(f"◆ M={M}: 整数解が消える端 {ie+1} より先（{first}）まで緩和が生き残った（未反証の端あり）。")
        elif ie + 1 > NMAX:
            notes.append(f"◆ M={M}: 整数解が端 {ie} まであり、判定器の範囲（端 {NMAX}）を超えるので調べていない。")
        elif orc and max(r["N"] for r in orc) >= min(ie + EXTRA, NMAX):
            notes.append(f"◆ M={M}: 端 {ie+1}〜{min(ie+EXTRA, NMAX)} を全部反証できなかった（三点共有の無限可行の候補、または判定器の限界）。")
        wit = ints[-1]["witness"]
        rows.append(f"| {M} | {ie}（{','.join(map(str, wit))}） | {known if known else '未決'} | {' '.join(cells) or '—'} | {first if first else '—'} |")
    gaps = sorted(firsts.items())
    if len(gaps) >= 2:
        notes.append("◆ 初反証端の並び（M→端）: " + "、".join(f"{m}→{f}" for m, f in gaps))
    out = ["| M | 整数解の最後の端（証人） | 既知の初不可端 | 判定器（✗=反証、?=未反証） | 初反証端 |",
           "|---|---|---|---|---|", *rows]
    return "\n".join(out), alarms, notes
