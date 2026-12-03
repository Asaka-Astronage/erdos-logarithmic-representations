"""Expand a joint prefix/mirror law on [0,17], then count its ordered sums and marginals."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm

def ordinary(hit):
    out=defaultdict(Q)
    for j in ([None] if hit else range(5)):
        # In the winning branch use mean-zero Y with variance 5/3.
        modes=[(Q(1), Q(2,5))] if hit else [(Q(1,8), Q(1,10)), (Q(3,40),Q(1,2))]
        for mass,t in modes:
            options=[]
            for e in range(5):
                a,b=1<<(4+e),1<<(13-e)
                options.append([(a+b,1)] if e==j else [(0,1-2*t),(a,t),(b,t)])
            for choices in product(*options):
                mask=0
                prob=mass
                for bits,w in choices:
                    mask|=bits
                    prob*=w
                if prob:out[mask]+=prob
    assert sum(out.values())==1
    return out

def check():
    from verify import moments,profile
    b=Q(4,35)
    anchor=Counter()
    for u,v in product(range(4),repeat=2):
        bits=(True,u==0,v==0,(u+v)%4==1)
        anchor[bits]+=Q(1,16)
    normals=[ordinary(0),ordinary(1)]
    law=defaultdict(Q)
    for x,weight in anchor.items():
        pair={}
        for i,j in combinations(range(4),2):
            both=sum(w for y,w in anchor.items() if y[i] and y[j])
            pair[i,j]=b*b*(1-x[i]*x[j])/(1-both)
        cases=dict(pair)
        for i in range(4):
            cases[i,]=b-sum(w for ij,w in pair.items() if i in ij)
        cases[()]=1-sum(cases.values())
        assert min(cases.values())>=0
        for indices,w in cases.items():
            if not w:continue
            hit=sum(x[i] for i in indices)
            assert hit<=1
            mask=sum(1<<i for i in range(4) if x[i])+sum(1<<(17-i) for i in indices)
            for bits,v in normals[hit].items():
                law[mask|bits]+=weight*w*v
    den=lcm(*(w.denominator for w in law.values()))
    table=[(m,int(den*w)) for m,w in law.items()]
    assert sum(law.values())==1
    obs=moments(table,17,[3,17],9)
    p=[1]+[Q(1,4)]*3+[Q(2,5)]*10+[b]*4
    assert all(a==(p[i] if i==j else p[i]*p[j]) for (i,j),a in obs.items())
    assert all(sum((m>>i)&(m>>(17-i))&1 for i in range(18))==2 for m in law)
    for x,w in anchor.items():
        prefix=sum(int(z)<<i for i,z in enumerate(x))
        assert sum(v for m,v in law.items() if m&15==prefix)==w
    print('anchored positive control (3,17):',len(law),'full atoms; all moments and the prefix law agree')
    for n in (360,361):
        p=profile(n)
        B=sum(p[i]*p[n-i] for i in range(10))
        assert sum(p[n-i] for i in range(10))<=Q(1,2)
        h=p[n//2] if n%2==0 else Q(0)
        V=1-B-h*h/2
        pairs=[(p[i],p[n-i]) for i in range(10,(n+1)//2)]
        assert sum(a*b for a,b in pairs)==V
        assert 0<=1-h/(2*(1-B))<=1
        for a,b in pairs:
            q=a*b/V
            assert 0 < 2*q < 1
            beta=Q(1,2)
            assert beta >= (2-a-b)*q/((1-2*q)*(1+q-a-b))
            assert beta <= min((z-q)*(1-2*q)/((1-z)*q) for z in (a,b))
    print('M=9 actual profile: prefix up to 9 glues at 360 and 361, rational tests')
