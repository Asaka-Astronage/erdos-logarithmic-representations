# 主張: 任意の λ (1≤λ<p)、位相、|t_S|,|t_F|≤8p² で 全整数 r_P≤8（順序付き、対角込み）、U_P≤4、各正差の出現数 ≤98、最小間隔 ≫p。
import random, sys
from collections import Counter
from fractions import Fraction as Fr
def build(p, lam, alpha, tS, tF):
    W = 128*p*p
    rows = [  # c, a, ranges, t, e
        (1000,3,[(Fr(10,100),Fr(62,100))],0,0),
        (1000,1,[(Fr(63,100),Fr(94,100))],0,1),
        (2300,2,[(Fr(20,100),Fr(32,100)),(Fr(50,100),Fr(58,100)),(Fr(64,100),Fr(77,100))],0,0),
        (745,4,None,tS,0),(1255,5,None,0,1),(1501,6,None,tF,0),(1799,7,None,0,0)]
    P = set()
    for c,a,rg,t,e in rows:
        for i in range(p):
            if rg is not None and not any(lo <= Fr(i,p) <= hi for lo,hi in rg): continue
            g = 4*p*i + (lam*a*i*i + alpha[a]) % p
            P.add(c*W + 8*(g+t) + e)
    return sorted(P)
def check(p, lam, alpha, tS, tF):
    P = build(p, lam, alpha, tS, tF)
    r = Counter(); U = Counter(); D = Counter()
    for x in range(len(P)):
        for y in range(len(P)):
            r[P[x]+P[y]] += 1
            if x < y: U[P[x]+P[y]] += 1; D[P[y]-P[x]] += 1
    gaps = min(b-a for a,b in zip(P,P[1:]))
    return len(P), max(r.values()), max(U.values()), max(D.values()), gaps
if __name__ == '__main__':
    random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
    p = int(sys.argv[1]) if len(sys.argv)>1 else 61
    worst = [0,0,0]
    for trial in range(int(sys.argv[3]) if len(sys.argv)>3 else 20):
        lam = random.randrange(1,p)
        alpha = {a: random.randrange(p) for a in range(1,8)}
        for a in (1,2,3): alpha[a] = p//2
        tS = random.randint(-8*p*p, 8*p*p); tF = random.randint(-8*p*p, 8*p*p)
        n, rmax, umax, dmax, gap = check(p, lam, alpha, tS, tF)
        assert rmax <= 8 and umax <= 4 and dmax <= 98
        worst = [max(worst[0],rmax), max(worst[1],umax), max(worst[2],dmax)]
        print(f"p={p} lam={lam} tS={tS} tF={tF} |P|={n} max r={rmax} max U={umax} max diffmult={dmax} min gap={gap}", flush=True)
    print("WORST r,U,diff:", worst, "claims: r<=8, U<=4, diff<=98")
