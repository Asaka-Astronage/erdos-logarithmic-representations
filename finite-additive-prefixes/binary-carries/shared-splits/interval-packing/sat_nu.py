"""問4：[1,N] を r ≤ K（全ての和 m ≤ 2N、順序つき）で覆う A⊂[0,N] のうち、標的の集合 T（⊂ 2 の冪）の U_t が互いに素になるものを kissat で探す。
   SAT の解は cuts.py の定義どおりの計算で検算する。UNSAT は kissat の判定のみ（証明書なし）。
   使い方: python3 -B sat_nu.py K Q [timeout秒] [並列数]   → 各 |T| について最大の T を探す"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sys, subprocess, itertools, os, json, time
from multiprocessing import Pool
import bases as et_kit
import cuts
import tempfile

def build(K, N, Q, T, extra_cover_from=1):
    nv = [0]; cl = []
    def new(): nv[0] += 1; return nv[0]
    x = [new() for _ in range(N + 1)]
    y = {}
    for a in range(N + 1):
        for b in range(a + 1, N + 1):
            v = new(); y[a, b] = v
            cl.extend([[-v, x[a]], [-v, x[b]], [v, -x[a], -x[b]]])
    def pv(a, b):
        if a == b: return x[a]
        return y[min(a, b), max(a, b)]
    cl.append([x[0]])
    for n in range(extra_cover_from, N + 1):
        cl.append([pv(a, n - a) for a in range(0, n // 2 + 1) if n - a <= N])
    def atmost(lits, k):
        n = len(lits)
        if n <= k: return
        s = [[new() for j in range(k)] for i in range(n)]
        for i, l in enumerate(lits):
            cl.append([-l, s[i][0]])
            if i > 0:
                for j in range(k): cl.append([-s[i - 1][j], s[i][j]])
                for j in range(1, k): cl.append([-l, -s[i - 1][j - 1], s[i][j]])
                cl.append([-l, -s[i - 1][k - 1]])
    for m in range(0, 2 * N + 1):
        lits = []
        for a in range(0, m // 2 + 1):
            b = m - a
            if b > N: continue
            if a == b: lits.append(x[a])
            else: lits += [y[a, b], y[a, b]]
        atmost(lits, K)
    # z[t,s] ⇐ s∈U_t。互いに素：¬z[t,s] ∨ ¬z[t',s]
    z = {}
    for t in T:
        for s in range(Q + 1):
            v = new(); z[t, s] = v
            for u in range(t + 1):
                a, b = s + u, Q - s + t - u
                if a <= N and b <= N: cl.append([-pv(a, b), v])
    for t, t2 in itertools.combinations(T, 2):
        for s in range(Q + 1): cl.append([-z[t, s], -z[t2, s]])
    return nv[0], cl, x

def solve(args):
    K, N, Q, T, tmo = args
    nv, cl, x = build(K, N, Q, T)
    fd, fn = tempfile.mkstemp(suffix=".cnf")
    os.close(fd)
    with open(fn, "w") as f:
        f.write(f"p cnf {nv} {len(cl)}\n"); f.write("".join(" ".join(map(str, c)) + " 0\n" for c in cl))
    t0 = time.time()
    try:
        out = subprocess.run(["kissat", "-q", fn], capture_output=True, text=True, timeout=tmo).stdout
    except subprocess.TimeoutExpired:
        os.remove(fn); return (K, N, Q, T, "TIMEOUT", None, tmo)
    os.remove(fn)
    dt = round(time.time() - t0, 1)
    if "s UNSATISFIABLE" in out: return (K, N, Q, T, "UNSAT", None, dt)
    assert "s SATISFIABLE" in out, out[:200]
    lits = set(int(w) for line in out.splitlines() if line.startswith("v ") for w in line[2:].split())
    A = [a for a in range(N + 1) if x[a] in lits]
    # 検算（SAT とは独立）
    assert et_kit.covers(A, N) and et_kit.rmax(A) <= K
    ms = [cuts.U_mask(A, Q, t) for t in T]
    assert all(m != 0 for m in ms) and all(ms[i] & ms[j] == 0 for i in range(len(T)) for j in range(i))
    return (K, N, Q, T, "SAT", A, dt)

if __name__ == "__main__":
    K = int(sys.argv[1]); Q = int(sys.argv[2]); tmo = int(sys.argv[3]) if len(sys.argv) > 3 else 120; par = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    E = [2 ** e for e in range(40) if 2 ** e < Q]
    res = []
    with Pool(par) as pool:
        for m in range(len(E), 1, -1):
            jobs = [(K, Q + max(T), Q, list(T), tmo) for T in itertools.combinations(E, m)]
            got = pool.map(solve, jobs)
            for g in got:
                print(json.dumps(dict(K=g[0], N=g[1], Q=g[2], T=g[3], res=g[4], A=g[5], sec=g[6])), flush=True)
            if any(g[4] == "SAT" for g in got): break
