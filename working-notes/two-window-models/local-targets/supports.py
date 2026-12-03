"""Five-point supports and the integer witnessing each reflected match."""
from collections import Counter
from itertools import combinations
from patterns import normalize, upper


def shapes(A):
    return Counter(normalize(row) for row in combinations(A,5))


def reflected(shape):
    return tuple(shape[-1]-x for x in reversed(shape))


def witness(X,Y):
    left,right=shapes(X),shapes(Y)
    predicted=sum(v*right[reflected(s)] for s,v in left.items())
    mixed=Counter(x+y for x in X for y in Y)
    from math import comb
    observed=sum(comb(v,5) for v in mixed.values())
    assert predicted==observed
    return predicted,max(mixed.values(),default=0)


def small_prefix(K,N):
    def grow(P,n):
        if n>N:
            return P
        for add in (False,True):
            C=P+[n] if add else P
            if 1<=sum(n-a in C for a in C)<=K:
                found=grow(C,n+1)
                if found is not None:
                    return found
    return grow([],0)


if __name__=='__main__':
    cases=[(1,0,[0]),(2,5,[0,1,3,5]),(3,12,small_prefix(3,12)),
           (4,55,[0,1,2,4,5,7,11,16,19,24,32,40,45,53]),
           (5,69,[0,1,3,4,5,6,10,15,17,23,31,39,47,55,63])]
    for K,N,P in cases:
        assert all(1<=sum(n-x in P for x in P)<=K for n in range(N+1))
        totals=shapes(P)
        orient=Counter((s[1]>s[-1]-s[-2])-(s[1]<s[-1]-s[-2]) for s in totals)
        overlaps=[witness([x for x in P if x<c],[x for x in P if x>=c])
                  for c in range(N+2)]
        print('K,N',K,N,'size',len(P),'distinct shapes (<,=,>)',
              *(orient[i] for i in (-1,0,1)), 'max cross five',max(a for a,b in overlaps),
              'max mixed',max(b for a,b in overlaps),'full U peak',max(upper(P).values(),default=0))
    # Non-vacuous equality controls: some disjoint reflected copies have five matches.
    X=[0,2,5,8,12,17,25]
    Y=[100-x for x in X]+[140-x for x in X[:6]]
    print('reflected control',witness(X,Y))
