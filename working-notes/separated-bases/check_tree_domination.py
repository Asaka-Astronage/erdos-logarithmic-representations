"""Small audits of the tree measure, time bisection, and compatible Fourier heights."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import cos, sin, pi, log
from random import Random


def main():
    rng=Random(883144)
    nodes=[(j,a) for j in range(3) for a in range(1<<j)]
    antichains=[]
    for bits in range(1<<len(nodes)):
        S=[v for i,v in enumerate(nodes) if bits>>i&1]
        if all(h%(1<<i)!=a for (i,a),(j,h) in combinations(S,2)):
            antichains.append(S)
    for bits in range(1<<len(nodes)):
        w={v:(1 if bits>>i&1 else 0)*F(1,2**v[0]) for i,v in enumerate(nodes)}
        m={}
        for (j,a) in reversed(nodes):
            m[j,a]=max(w[j,a],sum((m.get((j+1,a+k*2**j),0) for k in (0,1)),F()))
        assert m[0,0]==max(sum((w[v] for v in S),F()) for S in antichains)
        mu={(0,0):m[0,0]}
        for j,a in nodes[:3]:
            children=[(j+1,a+k*2**j) for k in (0,1)]
            excess=mu[j,a]-sum(m[v] for v in children)
            for v in children:mu[v]=m[v]+excess/2
        assert all(mu[v]>=w[v] for v in nodes)
    times=small=0
    for _ in range(28):
        X=[[F(rng.randrange(31),10) for _ in range(9)] for t in range(32)]
        term=sum(v*v for row in X for v in row)/(32*9)
        for depth in range(5):
            Y=[[(a+b)/2 for a,b in zip(x,y)] for x,y in zip(X[::2],X[1::2])]
            E=lambda ls:sum(v*v for row in ls for v in row)/(len(ls)*9)
            cost=sum((a-b)**2 for x,y in zip(X[::2],X[1::2]) for a,b in zip(x,y))/(len(Y)*9)
            assert E(X)-E(Y)==cost/4
            term-=cost/4;times+=len(Y)
            for row in Y:
                tail=sum(sum(v for v in row if v<q)/q for q in [F(1,2**k) for k in range(12)])/9
                assert tail<=2
                small+=1
            X=Y
        assert term==sum(v*v for v in X[0])/9
    fourier=0;max_ratio=0
    for moduli in ((1,2,6,12,36),(1,3,9,27),(1,2,8,16,32)):
        q=moduli[-1]
        for run in range(72):
            A=sorted(rng.sample(range(q),rng.randrange(1,q)))
            dif=Counter((a-b)%q for a in A for b in A)
            m=len(A);d=sum((v/m**2)*log(q*v/m**2) for v in dif.values())
            val=0.
            for i in range(1,len(moduli)):
                n=moduli[i];s=n//moduli[i-1]
                k=rng.choice([k for k in range(1,n) if k%s])
                weight=abs(sum(complex(cos(2*pi*k*a/n),sin(2*pi*k*a/n)) for a in A)/m)
                val+=weight**4
            assert val<=4*d+1.e-10
            if d>1.e-8:max_ratio=max(max_ratio,val/(4*d))
            fourier+=1
    examples=[]
    for i in range(1,7):
        q=4**i
        T={sum(d*4**j for j,d in enumerate(bits)) for bits in product(range(2),repeat=i)}
        A=T|{2*a for a in T}
        r=Counter(a+b for a in A for b in A)
        assert all(r[k]>0 for k in range(q))
        nxt=A|{a+q for a in T}|{2*a+2*q for a in T}
        d=Counter(a%q for a in nxt)
        assert all(d[a]==2+(a==0) for a in A)
        examples.append((q,len(A),max(r.values())))
    print("all weighted depth-two trees",1<<len(nodes),"antichains each",len(antichains))
    print("Hilbert time cuts",times,"dyadic small-density tests",small)
    print("Fourier height selections",fourier,"largest fraction of entropy bound",round(max_ratio,4))
    print("complementary digit union (modulus,count,ordered peak)",examples)
if __name__=="__main__":main()
