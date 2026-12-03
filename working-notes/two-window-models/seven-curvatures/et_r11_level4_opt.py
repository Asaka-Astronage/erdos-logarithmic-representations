import sys
from collections import Counter
from fractions import Fraction as Fr
p = int(sys.argv[1])
def curve(a, lam, alpha, rg):
    out = []
    for i in range(p):
        if rg and not any(lo <= Fr(i,p) <= hi for lo,hi in rg): continue
        out.append(4*p*i + (lam*a*i*i + alpha) % p)
    return out
res = []
for lam in range(1,p):
    A0 = curve(3, lam, p//2, [(Fr(10,100),Fr(62,100))]); B = curve(1, lam, p//2, [(Fr(63,100),Fr(94,100))])
    c = Counter(x+y for x in A0 for y in B); X = [v for v,k in c.items() if k==2]
    best = 0
    for a4 in range(p):  # α_4, α_5 自由: 和の剰余に効くのは α_4+α_5 だけ
        S = curve(4, lam, a4, None); T = curve(5, lam, 0, None)
        c2 = Counter(x+y for x in S for y in T); Y = [v for v,k in c2.items() if k==2]
        Yset = Counter();
        for x in X:
            for y in Y: Yset[x-y] += 1
        best = max(best, max(Yset.values()) if Yset else 0)
    res.append((best, lam, len(X)))
res.sort(reverse=True)
print("p", p, "top (count, lam, |X|):", res[:5], " p^2 =", p*p)
