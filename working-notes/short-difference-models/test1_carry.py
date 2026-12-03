# Test for approach 1: how do representations split into carry-free (a AND b == 0) and carry ones?
# Data: extremal K-valid prefixes from the landmarks file, and a greedy basis (toy, unbounded r).
import json, sys
from collections import defaultdict
def stats(A, N, name):
    S = set(A)
    by = defaultdict(lambda: [0, 0, 0, 0])   # weight -> [targets, targets with a carry-free rep, total reps, carry-free reps]
    for n in range(1, N + 1):
        w = bin(n).count("1")
        tot = cf = 0
        for a in A:
            if a > n: break
            if (n - a) in S:
                tot += 1
                if a & (n - a) == 0: cf += 1
        e = by[w]; e[0] += 1; e[1] += (cf > 0); e[2] += tot; e[3] += cf
    print(f"== {name}: N={N}, |A|={len(A)}")
    print(" weight targets  frac_with_carryfree_rep  mean_r  mean_carryfree_r  (trivial 2 if n in A)")
    for w in sorted(by):
        t, c, R, CF = by[w]
        print(f"  {w:2d} {t:7d}   {c/t:6.3f}                 {R/t:6.2f}  {CF/t:6.2f}")
    T = sum(v[0] for v in by.values()); C = sum(v[1] for v in by.values())
    R = sum(v[2] for v in by.values()); CF = sum(v[3] for v in by.values())
    print(f"  all {T}: frac targets with carry-free rep {C/T:.3f}; share of carry-free among all reps {CF/R:.3f}")
stats([0,1,2,4,5,7,11,16,19,24,32,40,45,53], 55, "K=4 extremal prefix (GHHP)")
stats([0,1,3,4,5,6,10,15,17,23,31,39,47,55,63], 69, "K=5 extremal prefix (GHHP)")
N, A = json.loads(open("greedy_32768.json").read())
stats(A, N, "greedy basis (max r 18)")
# random comparison: random set with the same counting function scale
import random
random.seed(1)
B = sorted(set([0] + [n for n in range(1, N + 1) if random.random() < 1.6 / n ** 0.5]))
stats(B, N, f"random set density 1.6/sqrt(n) (not a basis)")
