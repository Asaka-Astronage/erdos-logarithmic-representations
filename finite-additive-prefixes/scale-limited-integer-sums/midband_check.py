"""Illustration of Lemma 3 (middle band): for known bounded prefixes, the distribution of
min(x,y)/n over ALL representations of targets n in [N/2,N].  Observation only."""
W = {
 "GHHP K=4 N=55": [0,1,2,4,5,7,11,16,19,24,32,40,45,53],
 "GHHP K=5 N=69": [0,1,3,4,5,6,10,15,17,23,31,39,47,55,63],
 "restricted-Z K=3 c=4 N=19": [-49,-25,-9,-1,2,3,5,7,12,22,41,67],
}
for name, A in W.items():
    S = set(A); N = int(name.split("N=")[1])
    bins = [0, 0.05, 0.1, 0.2, 0.3, 0.4, 0.5001]
    cnt = [0]*(len(bins)-1); neg = 0; tot = 0
    for n in range(max(2, N//2), N+1):
        for a in A:
            b = n - a
            if b in S and a <= b:
                tot += 1
                q = a/n
                if q < 0: neg += 1; continue
                for i in range(len(bins)-1):
                    if bins[i] <= q < bins[i+1]: cnt[i] += 1; break
    print(name, "unordered reps of n in [N/2,N]:", tot, "| with a negative summand:", neg)
    for i in range(len(bins)-1):
        print(f"   min(x,y)/n in [{bins[i]:.2f},{bins[i+1]:.2f}): {cnt[i]}")
