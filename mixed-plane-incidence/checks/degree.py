"""Exact modular rank of the total-degree evaluation matrix, one old branch.
A pivot per monomial of a given degree excludes ANY nonzero polynomial of
that degree. The first dependence is an upper witness, verified by evaluation.
Requires numpy. All modular operations here use signed 64-bit integers.
"""
from math import isqrt
import argparse,json
from pathlib import Path
import numpy as np

def isprime(n): return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
def pts(old,p,M=((1,0),(0,1)),H=None):
    if H is None:H=old**2
    t=np.arange(old,dtype=np.int64)
    x,y=(np.asarray(M,dtype=np.int64)@np.stack([t,t*t]))%old
    w=x+old*y+H
    v=w//p%p
    assert len(set(zip(w%p,v)))==old
    return np.stack((w%p,v))
def min_deg(z,p):
    assert p<100000 and isprime(p)
    u,v=z
    n=u.size
    m=1+isqrt(2*n)
    k=(m+1)*(m+2)//2
    mat=np.zeros((n+k,k),dtype=np.int64)
    a=b=np.ones(n,dtype=np.int64)
    x=[a];y=[b];powers=[]
    for i in range(m):
        x.append(x[-1]*u%p);y.append(y[-1]*v%p)
    for d in range(m+1):
        for i in range(d+1):
            mat[:n,len(powers)]=x[i]*y[d-i]%p
            powers.append((i,d-i))
    mat[n:]=np.eye(k,dtype=np.int64)
    ref=mat[:n].copy()
    for j,(a,b) in enumerate(powers):
        ids=np.flatnonzero(mat[:n,j])
        if not ids.size:
            witness=mat[n:,j]
            assert witness[j]!=0 and not (ref@witness%p).any()
            assert j>=(a+b)*(a+b+1)//2
            return a+b,j
        h=ids[0]
        mat[:,j]=mat[:,j]*pow(int(mat[h,j]),-1,p)%p
        # Rows at earlier pivots are already zero away from pivot columns.
        cols=np.flatnonzero(mat[h,j+1:])+j+1
        if cols.size:
            c=mat[h,cols]
            # Only update the portion of the appended identity that can be nonzero.
            rows=np.flatnonzero(mat[:,j])
            subs=np.ix_(rows,cols)
            mat[subs]=(mat[subs]-mat[rows,j,None]*c)%p
    raise ArithmeticError('Expected a kernel')
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--history',type=Path,default=Path(__file__).resolve().parent.parent/'logs'/'mixed.json')
    args=ap.parse_args()
    hist=json.loads(args.history.read_text())['frozen']
    frames={r['p']:r['M'] for r in hist}
    print('ell   p     first possible by #points | before | standard h=1 | h=0 | saved old GL h=1')
    for ell,p in [(11,23),(23,47),(47,97),(97,197),(197,397),(397,797),(503,1019),(797,1597)]:
        assert isprime(ell) and isprime(p) and ell<p<=8*ell
        t=np.arange(ell,dtype=np.int64)
        assert min_deg(np.stack((t,t*t%ell)),ell)[0]==2
        d,_=min_deg(pts(ell,p),p)
        d0,_=min_deg(pts(ell,p,H=0),p)
        cap=next(j for j in range(ell+1) if (j+1)*(j+2)//2>ell)
        m=frames.get(ell)
        old='-' if m is None else str(min_deg(pts(ell,p,m),p)[0])
        print(f'{ell:3d} {p:4d}     {cap:3d}                      2        {d:3d}           {d0:3d}     {old}',flush=True)
        if ell<250:
            z=(np.array([[2,1],[1,1]])@pts(ell,p)+np.array([[3],[5]]))%p
            assert min_deg(z,p)[0]==d
    print('PASS. Exact elimination and kernel substitution, not an asymptotic proof.')
if __name__=='__main__':main()
