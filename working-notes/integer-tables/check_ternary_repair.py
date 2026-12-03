"""Finite checks of the ternary cofactor/domino proof using base-three digit masks."""
from itertools import combinations

def digitmask(inds):
    pts=[0]
    for i in inds:
        t=3**i
        pts=[q+j*t for q in pts for j in range(3)]
    return sorted(pts)
def runs(S):
    ans=[]
    for x in sorted(S):
        if ans and ans[-1][-1]+1==x:ans[-1].append(x)
        else:ans.append([x])
    return ans

def check(k):
    m=3**k
    cases=aligned=0
    for I in combinations(range(2*k),k):
        if 0 not in I:continue
        J=[i for i in range(1,2*k) if i not in I]
        R=set(digitmask([i-1 for i in J]))
        rl={len(z) for z in runs(R)}
        assert len(rl)==1 and next(iter(rl))%2==1
        # Only v_3(delta) above the highest selected digit is possible.
        step=3**(1+max(I))
        for delta in range(step,m*m,step):
            if delta%6!=3:continue
            T={x for x in R if x<delta//3}
            assert len(T)==delta//m
            assert {len(z) for z in runs(T)}==rl
            # A translated T subset must be a union of whole runs of R. All possible starts.
            for start in R:
                cases+=1
                E={x+start for x in T}
                if not E<=R:continue
                aligned+=1
                assert R-E and all(len(z)%2 for z in runs(R-E))
    return cases,aligned
for k in (2,3,4):
    i,j=check(k)
    print('m, candidate translates, contained translates leaving an odd run',3**k,i,j)
