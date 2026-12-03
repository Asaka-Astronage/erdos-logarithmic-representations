"""Construct rational laws for three consecutive residues, rooted at 0 in Z/17."""
import json
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from finite_search import basic_solution

def build():
    m=17
    masks=np.arange(1<<(m-1))
    masks=2*masks+1
    coords=[0]+[1<<j for j in range(1,m)]+[(1<<i)+(1<<j) for i,j in combinations(range(1,m),2)]
    off=[]
    for n in range(m):
        pp=[(i,(n-i)%m) for i in range(m) if i<(n-i)%m]
        v=sum((masks>>i)&(masks>>j)&1 for i,j in pp)
        off.append(v)
    p=F(3,10); z=F(17,200)
    b=[F(1)]+[p]*16+[z]*120
    den=lcm(*(x.denominator for x in b))
    out={}
    rng=np.random.default_rng(901)
    for n in range(m):
        candidates=masks[np.logical_and.reduce([((off[t]<=1) & ((off[t]>=1) | (((masks>>((9*t)%17))&1)>0))) for t in [(n-i)%m for i in range(3)]])]
        for size in (1500,6000,len(candidates)):
            sample=rng.choice(candidates,min(size,len(candidates)),replace=False)
            A=(np.bitwise_and.outer(coords,sample)==np.array(coords)[:,None]).astype(np.int8)
            res=linprog(np.zeros(len(sample)),A_eq=csr_matrix(A),b_eq=np.array(b,float),bounds=(0,None),method='highs')
            if not res.success:continue
            sel=res.x>1e-9
            try:
                w=basic_solution(A[:,sel].astype(object),np.array([int(v*den) for v in b],dtype=object))
            except (AssertionError,StopIteration,ZeroDivisionError):
                continue
            base=lcm(*(x.denominator for x in w))
            nums=[int(x*base) for x in w]
            if min(nums)<0:continue
            out[n]=[[int(mask),v] for mask,v in zip(sample[sel],nums) if v]
            break
        print('cyclic',n,len(out.get(n,[])),flush=True)
    if len(out)==m:
        Path('cyclic17.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':build()
