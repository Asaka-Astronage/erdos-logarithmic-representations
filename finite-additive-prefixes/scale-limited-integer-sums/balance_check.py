"""Illustration of Lemma 1 (balance lemma): fraction of targets having a delta-balanced
representation n = x + y, x,y in A, |x-y| <= 2*delta*n, for known bounded prefixes.
Also evaluates the two counting bounds on the same data.  Observation only."""
from collections import Counter
import math
W = {
 "GHHP K=4 N=55": [0,1,2,4,5,7,11,16,19,24,32,40,45,53],
 "GHHP K=5 N=69": [0,1,3,4,5,6,10,15,17,23,31,39,47,55,63],
 "allsums K=4 N=45": [0,1,2,4,5,7,11,16,19,24,32,40],
}
def stats(name, A):
    N = int(name.split("N=")[-1]); S = set(A)
    r = Counter(a+b for a in A for b in A)
    Kall = max(r.values()); Kpre = max(r[n] for n in range(N+1))
    print(f"{name}: |A|={len(A)}, max r on [0,N]={Kpre}, on all sums={Kall}")
    best = {}
    for n in range(1, N+1):
        ds = [abs(2*a-n) for a in A if n-a in S]
        best[n] = min(ds)/n if ds else None
    for delta in (0.02, 0.05, 0.1, 0.2, 0.3, 0.5):
        cnt = sum(1 for n in range(N//2, N+1) if best[n] is not None and best[n] <= 2*delta)
        tot = N - N//2 + 1
        print(f"   delta={delta:4}: targets in [N/2,N] with a delta-balanced rep: {cnt}/{tot};"
              f"  Lemma1 lower bound on sup r if all were balanced: {(math.log(2)**2)/(8*delta):.2f}")
    # direct check of the interval inequality |A∩I|^2 <= K(2g+1)
    viol = 0
    for g in range(0, N+1):
        for x in range(0, N+1):
            m = sum(1 for a in A if x <= a <= x+g)
            if m*m > Kall*(2*g+1): viol += 1
    print("   interval inequality |A∩[x,x+g]|^2 <= K_all(2g+1): violations =", viol)
for k, v in W.items(): stats(k, v)
