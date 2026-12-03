"""Check defective cyclic blocks using integer exact cover and polynomial coefficients."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path


def parameters(p,q,m):
    sums=Counter(x+y for x in p for y in q)
    assert len(sums)==m and max(sums.values())==1
    holes=[r for r in range(m) if not sums[r]]
    assert set(sums)==(set(range(m))-set(holes)) | {m+r for r in holes}
    # Identity FG=(1+...+X^{M-1})D on INTEGER coefficients.
    D=Counter({0:1})
    for r in holes:
        D[r]-=1
        D[r+1]+=1
    prod=Counter()
    for x,v in D.items():
        if v:
            for j in range(m):
                prod[x+j]+=v
    assert prod==sums
    s=1+max(holes,default=-1)
    g,h=(max(Counter(x+y for x,y in combinations_with_replacement(side,2)).values()) for side in (p,q))
    assert m<=4*g*h*3**s
    return g,h,s


def scan(m):
    full=(1<<m)-1
    total=0
    best=Fraction(0)
    example=None
    for a in range(1,m+1):
        if m%a or a*a>m:
            continue
        for tail in combinations(range(1,m),a-1):
            p=(0,*tail)
            mask=sum(1<<x for x in p)
            translates=[((mask<<j)|(mask>>(m-j)))&full for j in range(m)]
            def cover(current,q):
                nonlocal total,best,example
                if current==full:
                    g,h,s=parameters(p,q,m)
                    total+=1
                    ratio=Fraction(m,4*g*h)
                    if ratio>best:
                        best=ratio
                        example=dict(P=p,Q=sorted(q),g=g,h=h,s=s)
                    return
                free=full^current
                first=(free&-free).bit_length()-1
                for x in p:
                    j=(first-x)%m
                    if not current&translates[j]:
                        cover(current|translates[j],(*q,j))
            cover(mask,(0,))
    return dict(M=m,tiles=total,ratio=str(best),example=example)


if __name__=='__main__':
    with Path('evidence/cyclic.jsonl').open('w',buffering=1) as f:
        for m in range(1,31):
            f.write(json.dumps(scan(m))+'\n')
