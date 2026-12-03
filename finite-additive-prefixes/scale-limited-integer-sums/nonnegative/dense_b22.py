"""Dense B_2[2] sets (ordered r <= 4 for every sum) with |A| ~ theta sqrt(N), theta = 3/2 and 4/sqrt 7 > theta* = 1.4641.
A = S + m*C, S = Ruzsa's Sidon set mod m = p(p-1) ( x = i mod p-1, x = g^i mod p ), C = {0,1,3} or {0,1,4,6}.
Shows: 'size bound for r<=4 sets' + 'size lower bound for bases' can never contradict each other at K=4.
Also prints which fraction of [0, max] such a set covers (it is far from a basis)."""
import sys, math
from collections import Counter
def prim_root(p):
    for g in range(2, p):
        x = 1; ok = True
        for i in range(1, p-1):
            x = x*g % p
            if x == 1: ok = False; break
        if ok: return g
def ruzsa(p):
    g = prim_root(p); m = p*(p-1); S = []
    for i in range(1, p):
        gi = pow(g, i, p)
        # CRT: x = i mod (p-1), x = gi mod p
        x = next(x for x in range(i % (p-1), m, p-1) if x % p == gi)
        S.append(x)
    return sorted(S), m
for p in (11, 23, 47, 97):
    S, m = ruzsa(p)
    for C in ([0, 1], [0, 1, 3], [0, 1, 4, 6]):
        A = sorted(s + m*c for s in S for c in C)
        r = Counter(a+b for a in A for b in A)
        N = max(A); k = len(A)
        cov = sum(1 for n in range(N+1) if r[n] > 0)/(N+1)
        print(f"p={p} C={C}: |A|={k}, A in [0,{N}], max ordered r={max(r.values())}, |A|/sqrt(N)={k/math.sqrt(N):.4f}"
              f" (limit {len(C)/math.sqrt(max(C)+1):.4f}), fraction of [0,N] covered by A+A: {cov:.3f}")
# K=6 (ordered r <= 6): C = {0,1,2} has ordered r_C <= 3, limit 3/sqrt 3 = 1.732 > sqrt(8/pi) = 1.5958
for p in (23, 97):
    S, m = ruzsa(p); C = [0, 1, 2]
    A = sorted(s + m*c for s in S for c in C); r = Counter(a+b for a in A for b in A); N = max(A)
    print(f"K=6: p={p} C={C}: |A|={len(A)}, max ordered r={max(r.values())}, |A|/sqrt(N)={len(A)/math.sqrt(N):.4f} (limit {3/math.sqrt(3):.4f})")
