"""Verify the degree-four multiplier obstructions on the full 17-bit cube."""
from math import comb
from pathlib import Path
import json
import numpy as np

def zeta(x,sign,p):
    v=x.copy()
    step=1
    while step<len(v):
        rows=v.reshape(-1,2*step)
        rows[:,:step]=(rows[:,:step]+sign*rows[:,step:])%p
        step*=2
    return v

def verify(path):
    data=json.loads(path.read_text())
    free=data['free']; w=len(free); p=data['p']
    fixed=set(data['fixed'])
    assert set(free).isdisjoint(fixed) and w==len(set(free))
    assert all(0<=x<=56 for x in [*fixed,*free]) and 0 in fixed
    masks=np.arange(1<<w,dtype=np.int64)
    bits=[True if i in fixed else ((masks>>free.index(i))&1 if i in free else False)
          for i in range(57)]
    mom=np.zeros(len(masks),dtype=np.int64)
    for m,c in data['moment'].items(): mom[int(m)]=c
    weights=zeta(mom,-1,p)
    assert weights.sum()%p==1
    allowed=np.array([m.bit_count()<=4 for m in range(len(masks))])
    assert int(allowed.sum())==sum(comb(w,i) for i in range(5))
    for n in range(1,57):
        r=np.zeros(len(masks),dtype=np.int64)
        for i in range(n+1): r+=bits[i]*bits[n-i]
        row=np.ones_like(r)
        for j in range(1,5):row=row*(r-j)%p
        vals=zeta(weights*row%p,1,p)
        assert not vals[allowed].any(),(path,n)
    print(path,p,w,56*allowed.sum(),'rows verified; positive mass 1')
if __name__=='__main__':
    for path in sorted(Path('.').glob('strong_p*.json')):verify(path)
