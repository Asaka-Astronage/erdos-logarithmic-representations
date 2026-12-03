import random, sys
from collections import Counter
from et_r11_sevenbands_check import build
p = int(sys.argv[1]); random.seed(5)
W = 128*p*p
best = []
for trial in range(int(sys.argv[2])):
    lam = random.randrange(1,p)
    alpha = {a: random.randrange(p) for a in range(1,8)}
    for a in (1,2,3): alpha[a] = p//2
    tS = random.randint(-8*p*p, 8*p*p); tF = random.randint(-8*p*p, 8*p*p)
    P = build(p, lam, alpha, tS, tF)
    U = Counter()
    for x in range(len(P)):
        for y in range(x+1, len(P)): U[P[x]+P[y]] += 1
    s4 = sum(1 for n,c in U.items() if c==4 and abs(n-2000*W) < 2*W)
    f4 = sum(1 for n,c in U.items() if c==4 and abs(n-3300*W) < 2*W)
    best.append((s4, f4, lam))
    print(f"lam={lam} #s(U=4,2000帯)={s4} ({s4/p**2:.3f} p^2)  #f(U=4,3300帯)={f4} ({f4/p**2:.3f} p^2)", flush=True)
