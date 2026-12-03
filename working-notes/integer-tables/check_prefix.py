"""Exhaust all pairs of subsets up to a fixed diameter and verify a truncated radix extraction."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
import sys


def extract(p,q,length):
    """Return factor subsets X,Y whose direct sum is an interval, with all endpoints in the original sets."""
    if length<2:
        return {0},{0}
    if 1 not in p:
        y,x=extract(q,p,length)
        return x,y
    g=next((i for i in range(1,length) if i not in p),length)
    if g==length:
        return set(range(g)),{0}
    last=(length-1)//g  # all g-blocks of indices 0,...,last-1 have their lookahead target
    if last<=1:
        return set(range(g)),{0,g}
    u={i for i in range(last) if g*i in p}
    v={i for i in range(last) if g*i in q}
    for i in range(last):
        assert (set(range(g*i,g*i+g)) & p)==(set(range(g*i,g*i+g)) if i in u else set())
        assert q.intersection(range(g*i+1,g*i+g))==set()
        assert sum(i-j in v for j in u)==1
    x,y=extract(u,v,last)
    return {s*g+t for s in x for t in range(g)},{s*g for s in y}


def bitprefix(p,q):
    seen=twice=0
    for a in p:
        line=q<<a
        twice|=seen&line
        seen|=line
    bad=twice|~seen
    return (bad&-bad).bit_length()-1


def run(m):
    tables=[]
    for mask in range(1,1<<(m+1),2):
        values={j for j in range(m+1) if mask>>j&1}
        peak=max(Counter(x+y for x in values for y in values).values())
        tables.append((mask,values,peak))
    low=Fraction(10); best=Fraction(10); num=0
    equality=[]
    for ix,(mask,p,kp) in enumerate(tables):
        for qmask,q,kq in tables[ix:]:
            length=bitprefix(p,qmask)
            x,y=extract(p,q,length)
            h=len(x)*len(y)
            assert x<=p and y<=q and {a+b for a in x for b in y}==set(range(h))
            assert {max(x)-a for a in x}==x and {max(y)-b for b in y}==y
            assert 2*h>=length
            ratio=Fraction(h,length)
            if ratio<low:
                low=ratio; worst=(sorted(p),sorted(q),length,h)
            rr=Fraction(kp*kq,length)
            if rr<best:
                best=rr; witness=(sorted(p),sorted(q),length,kp,kq)
            num+=1
    print("diam",m,"pairs",num,"block_min",low,worst,"peak_product_min",best,witness)


if __name__=='__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 8)
