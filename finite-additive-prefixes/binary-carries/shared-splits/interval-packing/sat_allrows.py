"""問4 の裏返し：「全ての行 Q∈[Q0,Q1] で ν_A(Q,E_pow) ≥ m」となる r ≤ K の接頭辞 [1,N] があるか（標的は 2 の冪 t<Q、Q+t ≤ N）。
   あれば「ν が小さい行が必ず残る」という弱い形（下極限）も、この範囲では強制されない。
   python3 -B sat_allrows.py K N Q0 Q1 m timeout"""
import sys, itertools, json, os, subprocess, time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import bases as et_kit
import cuts, tempfile
from sat_nu import build
K, N, Q0, Q1, m, tmo = map(int, sys.argv[1:7])
nv, cl, x = build(K, N, 1, [])
y = {}; v = N + 1
for a in range(N + 1):
    for b in range(a + 1, N + 1): v += 1; y[a, b] = v
def pv(a, b): return x[a] if a == b else y[min(a, b), max(a, b)]
def new():
    global nv; nv += 1; return nv
for Q in range(Q0, Q1 + 1):
    E = [2 ** e for e in range(40) if 2 ** e < Q and Q + 2 ** e <= N]
    assert len(E) >= m
    sel = {t: new() for t in E}; z = {}
    for t in E:
        for s in range(Q + 1):
            z[t, s] = new()
            for u in range(t + 1): cl.append([-pv(s + u, Q - s + t - u), z[t, s]])
    for t, t2 in itertools.combinations(E, 2):
        for s in range(Q + 1): cl.append([-sel[t], -sel[t2], -z[t, s], -z[t2, s]])
    for comb in itertools.combinations(E, len(E) - m + 1): cl.append([sel[t] for t in comb])
fd,fn=tempfile.mkstemp(suffix=".cnf")
os.close(fd)
with open(fn, "w") as f:
    f.write(f"p cnf {nv} {len(cl)}\n"); f.write("".join(" ".join(map(str, c)) + " 0\n" for c in cl))
t0 = time.time()
try: out = subprocess.run(["kissat", "-q", fn], capture_output=True, text=True, timeout=tmo).stdout
except subprocess.TimeoutExpired: out = "TIMEOUT"
os.remove(fn); dt = round(time.time() - t0, 1)
d = dict(K=K, N=N, Q0=Q0, Q1=Q1, m=m, sec=dt)
if "s UNSATISFIABLE" in out: d["res"] = "UNSAT"
elif "s SATISFIABLE" in out:
    lits = set(int(w) for line in out.splitlines() if line.startswith("v ") for w in line[2:].split())
    A = [a for a in range(N + 1) if x[a] in lits]
    assert et_kit.covers(A, N) and et_kit.rmax(A) <= K
    nus = []
    for Q in range(Q0, Q1 + 1):
        E = [2 ** e for e in range(40) if 2 ** e < Q and Q + 2 ** e <= N]
        nus.append(cuts.nu_exact([cuts.U_mask(A, Q, t) for t in E])[0])
    assert min(nus) >= m
    d.update(res="SAT", A=A, nus=nus)
else: d["res"] = "TIMEOUT"
print(json.dumps(d), flush=True)
