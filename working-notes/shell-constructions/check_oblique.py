"""Test oblique digit changes, integer carries and compatible or opposed old permutations."""
import json
from collections import Counter
from itertools import permutations
from check_geometry import make
from check_singer import convol,max_window


def chart(t,k,m):
    return {(x*m+y) for u in t for v in t
            for x,y in [((u+(k+1)*v)%m,(u+k*v)%m)]}


def run(d):
    m,u,v,_=make(2,d,301130)
    p=sorted(u)
    x=m*m
    raw=[]
    for k in sorted({(2**j-1)%m for j in range(2*d+1)}):
        a=chart(u,k,m)
        b=chart(v,k,m)
        assert len(a)==len(u)**2 and len(b)==len(v)**2
        assert max_window(a,m,x)<=4
        row=Counter(y//m for y in b)
        assert max(row.values())<=8*2**4
        adj={z for y in b for z in (y,(y-m)%x)}
        assert min(convol(a,adj,x))>=1
        assert len({(-n)%(m+1) for n in a})<=2*len(u)
        if k==1:
            assert max(Counter(n%m for n in a).values())<=2
        raw.append((k,a,b))
    cap=[max(convol(a,b,m)) for a,b in ((u,u),(u,v),(v,v))]
    maxima=[0,0,0]
    for k,a,b in raw:
        for h,c,e in raw:
            for j,(s,t) in enumerate(((a,c),(a,e),(b,e))):
                observed=max(convol(s,t,x))
                assert observed<=2*cap[j]**2
                maxima[j]=max(maxima[j],observed)
    criterion=raw[1][1] if raw[1][0]==1 else chart(u,1,m)
    hostile=[]
    if d<=2:
        for h in permutations(p):
            r={a+m*((v+b)%m) for a,b in zip(p,h) for v in p}
            hostile.append(max(convol(r,criterion,x)))
    return dict(q=2**d,m=m,x=x,slopes=[k for k,_,_ in raw],
                max_integer_cyclic_mixed=maxima,cap=cap,
                deterministic_dense_low=max(convol(chart(u,0,m),criterion,x)),
                other_old_peaks=Counter(hostile))


if __name__=='__main__':
    for d in (1,2,3):
        print(json.dumps(run(d)),flush=True)
