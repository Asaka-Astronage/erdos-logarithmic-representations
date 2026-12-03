"""Search short numerator polynomials for product moments."""
import math
from itertools import product

def profile(e, o, n):
    c = [1.]
    for i in range(1, n//2+1):
        c.append(c[-1]*(1-1/(2*i)))
    return [sum(a*c[k//2-i] for i,a in enumerate(e if k%2==0 else o) if 2*i<=k) for k in range(n+1)]

def inspect(p,n):
    edges=[(p[i],p[n-i]) for i in range(1,(n+1)//2)]
    v=sum(a*b for a,b in edges)
    u=p[n]
    h=p[n//2] if n%2==0 else 0
    if v>1-u+1e-10: return -1,-1
    margins=[]
    for denom in [1-u,v]:
        gap=1.
        for a,b in edges:
            if not a*b: continue
            q=a*b/denom
            if 2*q>=1: gap=-1;break
            loss=2*q*q*(2-a-b)/((1-q)*(1-2*q))
            gap=min(gap,min(a,b)-2*q,1-a-b-loss)
        margins.append(gap)
    if v<(1-u)*(1-h)-1e-10: margins[1]=-1
    return margins

def family(d):
    c=[math.comb(2*j,j)/4**j for j in range(d+1)]
    o=[v/sum(c) for v in c]
    e=[1]+[v/2 for v in o]
    e[1]-=.5
    return e,o

if __name__=='__main__':
    for d in range(1,10):
        e,o=family(d)
        p=profile(e,o,150)
        chk=[inspect(p,n) for n in range(1,151)]
        last=lambda idx:max([0]+[n for n,vs in enumerate(chk,1) if vs[idx]<-1e-10])
        print(d, max(p[1:]),last(0),last(1),[n for n,vs in enumerate(chk,1) if vs[0]<-1e-10][:20])

def branch_ok(edges,denom):
    lo,hi=0.,float("inf")
    for a,b in edges:
        if not a*b: continue
        q=a*b/denom
        if 2*q>=1 or 1+q-a-b<=0: return False
        hi=min(hi,(min(a,b)-q)*(1-2*q)/((1-min(a,b))*q))
        lo=max(lo,(2-a-b)*q/((1-2*q)*(1+q-a-b)))
    return lo<=hi+1e-12

def get_flags(p,n):
    e=[(p[i],p[n-i]) for i in range(1,(n+1)//2)]
    v=sum(a*b for a,b in e)
    u=p[n]
    h=p[n//2] if n%2==0 else 0.
    cap=v<=1-u+1e-10
    cover=v>=(1-u)*(1-h)-1e-10
    return (cap,cover,cap and branch_ok(e,1-u),cap and cover and branch_ok(e,v))

if __name__=='__main__':
    for d in range(2,8):
        for eq in [False,True]:
            e,o=family(d)
            if eq: e=[1.]
            p=profile(e,o,200)
            flags=[get_flags(p,n) for n in range(1,201)]
            print(eq,d, [[n for n,row in enumerate(flags,1) if not row[i]][-10:] for i in range(4)])
