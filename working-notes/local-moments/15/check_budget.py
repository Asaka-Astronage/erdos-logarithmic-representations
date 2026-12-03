"""Finite exact tests of the Fourier decomposition and of trimming early sums."""
from collections import Counter
from fractions import Fraction as F
from math import comb
from itertools import product

def convolution(a,b):
    out=Counter()
    for i,x in a.items():
        for j,y in b.items(): out[i+j]+=x*y
    return out

def fourier():
    # Exact Laurent polynomials. W and h are nonnegative, and have mean one.
    weight={0:1}
    for frequency in (6,14,20):
        weight=convolution(weight,{-frequency:F(1,3),0:1,frequency:F(1,3)})
    weight={k:v/weight[0] for k,v in weight.items()}
    kernel={-2:F(1,16),-1:F(-1,4),0:F(1),1:F(-1,4),2:F(1,16)}
    def expect(poly):
        return sum(v*weight.get(-k,0) for k,v in poly.items())
    def dilate(poly,i):
        return {k*i:v for k,v in poly.items()}
    counts=Counter()
    for i in range(1,51):
        for j in range(i+1,52):
            pi,pj=dilate(kernel,i),dilate(kernel,j)
            raw=expect(convolution(pi,pj))
            diag=expect(dilate({k:v*v for k,v in kernel.items()},i+j))
            unequal=sum(v*w*weight.get(-a*i-b*j,0) for a,v in kernel.items()
                        for b,w in kernel.items() if a*b and a!=b)
            assert raw==diag+(expect(pi)-1)+(expect(pj)-1)+unequal
            counts['off']+=bool(unequal)
            counts['diagonal']+=diag!=1
            counts['nonproduct']+=raw!=expect(pi)*expect(pj)
    assert min(counts.values())>0
    print('Laurent constant terms: 1275 pairs, nonzero terms',dict(counts))

def thin(l,n):
    c=[F(comb(2*i,i),4**i) for i in range(n//2+1)]
    # D_l = (1-z) times the partial sums of central binomial coefficients.
    d=[c[0]]+[c[i]-c[i-1] for i in range(1,l+1)]
    def odd(k): return sum((c[k-i] for i in range(3*l,4*l) if i<=k),F(0))/l
    p=[]
    for i in range(n+1):
        k=i//2
        p.append(odd(k) if i%2 else
                 sum(d[j]*c[k-j] for j in range(min(l,k)+1))+(1-c[l])*odd(k))
    return p

def budgets():
    l=8
    end=320
    p=thin(l,end)
    assert all(v==0 for v in p[1:2*l+2])
    moved={24:26,54:56,60:62,141:143}
    a=p.copy()
    for u,v in moved.items():
        assert p[u] and p[v]
        a[u]=F(0)
        a[v]+=p[u]
    exceptional=set(moved)|set(moved.values())
    removals={}
    used=Counter()
    early=Counter()
    for s in range(1,end+1):
        old=sum(p[i]*p[s-i] for i in range(s+1))
        assert old<=2 and (s<16*l or old==2)
        edges=[(i,s-i) for i in range(1,(s+1)//2) if a[i]*a[s-i]]
        diag=a[s//2]**2/2 if s%2==0 else F(0)
        raw=a[s]+diag+sum(a[i]*a[j] for i,j in edges)
        if s in exceptional:
            for i,j in edges: removals[i,j]=a[i]*a[j]
        elif raw>1:
            early['trimmed sums']+=1
            excess=raw-1
            # Pick available edges with small prior load and skip transferred points.
            choices=[(i,j) for i,j in edges if i not in exceptional and j not in exceptional]
            choices.sort(key=lambda t:(max(used[t[0]],used[t[1]]),-a[t[0]]*a[t[1]],t))
            for i,j in choices:
                amount=min(excess,a[i]*a[j])
                removals[i,j]=amount
                used.update((i,j))
                early['partial last edge']+=amount<a[i]*a[j]
                excess-=amount
                if not excess: break
            assert not excess
    # Recount full ordered convolution directly, subtracting both orders.
    for s in range(1,end+1):
        full=F(0)
        for i in range(s+1):
            j=s-i
            full+=a[i]*a[j]-removals.get((min(i,j),max(i,j)),0)
        assert full<=2,(s,full,a[s],a[s//2])
    assert early['trimmed sums'] and early['partial last edge']
    print('Early transfers at',moved,'checked all',end,'sums;',dict(early),
          'maximum nonexceptional trimming degree',max(used.values()))

if __name__=='__main__':
    fourier();budgets()
