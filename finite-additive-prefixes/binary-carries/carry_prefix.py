"""N_s(K): longest prefix [0,N] with A ⊂ [0,N], ordered r_A(n) <= K for all n<=N,
and every n<=N has at least one ordered pair (a,b), a+b=n, whose binary addition has
longest carry run <= s.  s = None: no carry restriction (= usual N(K)).
Uses kissat via DIMACS."""
import subprocess, sys, itertools, tempfile, os

def carry_run(a, b):
    c = 0; run = 0; best = 0
    while a or b or c:
        t = (a & 1) + (b & 1) + c
        c = 1 if t >= 2 else 0
        run = run + 1 if c else 0
        best = max(best, run)
        a >>= 1; b >>= 1
    return best

class CNF:
    def __init__(s): s.n = 0; s.cl = []
    def v(s): s.n += 1; return s.n
    def add(s, c): s.cl.append(c)

def atmost(cnf, lits, t):
    """sequential counter: sum(lits) <= t"""
    if t < 0:
        for l in lits: pass
        cnf.add([]); return
    if t >= len(lits): return
    if t == 0:
        for l in lits: cnf.add([-l])
        return
    n = len(lits)
    S = [[cnf.v() for j in range(t)] for i in range(n)]
    cnf.add([-lits[0], S[0][0]])
    for j in range(1, t): cnf.add([-S[0][j]])
    for i in range(1, n):
        cnf.add([-lits[i], S[i][0]]); cnf.add([-S[i-1][0], S[i][0]])
        for j in range(1, t):
            cnf.add([-lits[i], -S[i-1][j-1], S[i][j]]); cnf.add([-S[i-1][j], S[i][j]])
        cnf.add([-lits[i], -S[i-1][t-1]])

def solve(N, K, s):
    cnf = CNF(); x = [cnf.v() for _ in range(N+1)]
    for n in range(N+1):
        ys, cov = [], []
        for a in range(0, n//2 + 1):
            b = n - a
            if a < b:
                y = cnf.v(); cnf.add([-y, x[a]]); cnf.add([-y, x[b]]); cnf.add([y, -x[a], -x[b]])
                ys.append(y)
            else:
                y = x[a]
            if s is None or carry_run(a, b) <= s: cov.append(y)
        cnf.add(cov)  # coverage by a short-carry pair
        mid = x[n//2] if n % 2 == 0 else None
        # 2*sum(ys) + [mid] <= K
        atmost(cnf, ys, K//2)
        if mid is not None and K % 2 == 0 and K//2 >= 1:
            # mid true -> sum ys <= (K-1)//2 = K//2 - 1 ; encode with guard
            g = ys
            if len(g) > K//2 - 1:
                # sum(ys) + K/2*mid <= K/2 : add mid copies
                atmost(cnf, ys + [mid]*1, K//2) if K//2 == 1 else atmost_guard(cnf, ys, K//2 - 1, mid)
    with tempfile.NamedTemporaryFile('w', suffix='.cnf', delete=False) as f:
        f.write(f"p cnf {cnf.n} {len(cnf.cl)}\n")
        for c in cnf.cl: f.write(" ".join(map(str, c)) + " 0\n")
        fn = f.name
    r = subprocess.run(["kissat", "-q", fn], capture_output=True, text=True)
    os.unlink(fn)
    if r.returncode == 10:
        vals = set(int(t) for line in r.stdout.splitlines() if line.startswith('v') for t in line.split()[1:])
        return [i for i in range(N+1) if x[i] in vals]
    assert r.returncode == 20, r.returncode
    return None

def atmost_guard(cnf, lits, t, g):
    """g -> sum(lits) <= t"""
    if t >= len(lits): return
    n = len(lits)
    if t == 0:
        for l in lits: cnf.add([-g, -l]);
        return
    S = [[cnf.v() for j in range(t)] for i in range(n)]
    cnf.add([-lits[0], S[0][0]])
    for j in range(1, t): cnf.add([-S[0][j]])
    for i in range(1, n):
        cnf.add([-lits[i], S[i][0]]); cnf.add([-S[i-1][0], S[i][0]])
        for j in range(1, t):
            cnf.add([-lits[i], -S[i-1][j-1], S[i][j]]); cnf.add([-S[i-1][j], S[i][j]])
        cnf.add([-g, -lits[i], -S[i-1][t-1]])

def check(A, N, K, s):
    from collections import Counter
    c = Counter(a+b for a in A for b in A)
    for n in range(N+1):
        assert 1 <= c[n] <= K, (n, c[n])
        assert s is None or any(carry_run(a, n-a) <= s for a in A if n-a in A)
    return True

def maxN(K, s, cap=400):
    N = 0; best = None
    while N <= cap:
        A = solve(N, K, s)
        if A is None: return N-1, best
        check(A, N, K, s); best = A; N += 1
    return None, best

if __name__ == "__main__":
    for K in map(int, sys.argv[1].split(',')):
        for s in sys.argv[2].split(','):
            ss = None if s == 'inf' else int(s)
            N, A = maxN(K, ss)
            print(f"K={K} s={s} N_s(K)={N} A={A}", flush=True)
