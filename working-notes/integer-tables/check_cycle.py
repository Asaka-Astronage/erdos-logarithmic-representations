"""Joint feasibility on ordinary integer sets; every side in a cycle is reused unchanged."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from collections import Counter

@lru_cache(None)
def discrepancy(a,b):
    n=a[-1]+b[-1]+1
    s=Counter(x+y for x in a for y in b)
    error=0
    total=0
    for i in range(n):
        total+=s[i]
        error=max(error,abs(total*n-(i+1)*len(a)*len(b)))
    return Fraction(error,n*len(a)*len(b)), n


def set_family(m, diam):
    return [(0,)+z for z in combinations(range(1,diam+1),m-1)]


def triangle(m, diam, spread):
    g=set_family(m,diam)
    best=None
    count=0
    for a,b,c in combinations_with_replacement(g,3):
        edges=[discrepancy(*sorted(t)) for t in [(a,b),(b,c),(a,c)]]
        vals, widths=zip(*edges)
        if max(widths)>spread*min(widths):continue
        count+=1
        if best is None or max(vals)<best[0]: best=(max(vals),a,b,c,vals,widths)
    return count,best


if __name__=='__main__':
    for m,diam in ((2,7),(3,7),(4,7)):
        for spread in (1,2):
            count,best=triangle(m,diam,spread)
            print('triangle',m,diam,'width ratio at most',spread,'cases',count,'best d',best[0],
                  'sets',best[1:4],'edge errors',*(str(x) for x in best[4]),'widths',best[5])
    # An even cycle can succeed with exact discrete interval distributions in all four pairs.
    a,b=(0,1,2),(0,3,6)
    print('four equal widths', [str(discrepancy(x,y)[0]) for x,y in ((a,b),(b,a),(a,b),(b,a))])
    # Extremely separated widths are a control. One factor can be a singleton in the unrestricted theorem.
    for t in (4,16,64,256):
        a=tuple(range(t)); b=(0,1); c=(0,)
        print('separated',t,[(str(z),n) for z,n in (discrepancy(a,b),discrepancy(a,c),discrepancy(b,c))])
