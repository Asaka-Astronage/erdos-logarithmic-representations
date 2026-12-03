"""Exact finite controls for the phase and redistribution arguments."""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb, prod

def check_slopes():
    I=lambda t: F(2,5)<t%1<F(3,5)
    sums=lambda t: t%1<F(1,5) or t%1>F(4,5)
    edges=sorted({F(0),F(1)}|{F(5*k+a,5*t) for t in [1,3,5,7] for k in range(t) for a in range(1,5)})
    probes=edges+[ (a+b)/2 for a,b in zip(edges,edges[1:]) ]
    for x in probes:
        if I(x):
            assert not sums(3*x)
            if I(3*x):
                assert all(not sums(t*x) for t in [5,7])
    valid=0
    for seq in product(range(2),repeat=8):
        bits=(1,)+seq
        if sum(bits[i]*bits[j] for i in range(9) for j in range(9) if i+j==8)<=3:
            assert bits[1]<=sum(bits[1]*(1-bits[t]) for t in [3,5,7])
            valid+=1
    a={0,1,3,5,7}
    assert sum(8-i in a for i in a)==4
    print('phase arcs: endpoints and complementary intervals',len(probes),'row 8 legal assignments',valid,'over-cap control r(8)=4')

def profile(l,n):
    c=[F(comb(2*k,k),4**k) for k in range(n//2+1)]
    def val(i):
        k=i//2
        smooth=sum((c[k-j] for j in range(3*l,4*l) if j<=k),F(0))/l
        if i%2:return smooth
        # D_l coefficients from binomial(1/2,j)(-1)^j.
        return (1-c[l])*smooth+c[k]-sum(c[j-1]*c[k-j]/(2*j) for j in range(1,min(l,k)+1))
    return [F(val(i)) for i in range(n+1)]

def check_transfer():
    P,D,l=211,2,2
    H=4*D**2
    p=profile(l,P)
    small=[a for a in range(-D,D+1) if a]
    ban={(i,j) for i in range(1,P) for j in range(i+1,P) if any((a*i+b*j)%P==0 for a,b in product(small,repeat=2))}
    edges={(i,(P-a*i*pow(b,-1,P))%P) for i in range(1,P) for a,b in product(small,repeat=2)}
    assert ban=={(i,j) for i,j in edges if i<j}
    transfers=0
    for s in range(81,P):
        ds={(i,s-i):p[i]*p[s-i] for i in range(1,(s+1)//2)}
        removed=[e for e in ds if e in ban]
        assert 2*len(removed)<=H
        for i,j in removed:
            v=ds[i,j];ds[i,j]=0
            if not v:continue
            for t in range(1,H+5):
                dest=tuple(sorted((i+2*t,j-2*t)))
                if dest in ds and dest not in ban and p[dest[0]]*p[dest[1]]>0:break
            else:raise AssertionError(s)
            assert v<=160*2**t*p[dest[0]]*p[dest[1]]
            ds[dest]+=v
            transfers+=1
        h=p[s//2] if s%2==0 else F(0)
        assert sum(ds.values())==1-p[s]-h*h/2
    upper=1+2*(11+F(11,3))
    tail=F(2*11**4,3*512**3)
    assert 8*upper*tail<F(1,8)
    print('weighted relocation:',P,D,l,'sums',P-81,'positive transfers',transfers,'Fourier tail bound',8*upper*tail)

def spline(x):
    u=32*(x%1-F(7,16))
    if not 0<u<4:return F(0)
    return F(32,6)*sum((-1)**k*comb(4,k)*max(0,u-k)**3 for k in range(5))

def check_anchor():
    P=127
    sites=(2,4,17,110)
    d=len(sites)
    raw=[[spline(F(i*(2*u+1),2*P)) for i in sites] for u in range(P)]
    mean=[sum(v[j] for v in raw)/P for j in range(d)]
    assert min(mean)>0
    pairs=list(combinations(range(d),2))
    cs={(i,j):sum(v[i]*v[j] for v in raw)/(P*mean[i]*mean[j]) for i,j in pairs}
    assert cs[0,1]==cs[2,3]==0
    assert any(val!=1 for val in cs.values() if val)
    R={e:0 if not c else (2 if e==(0,2) else 1) for e,c in cs.items()}
    assert R[0,2]==2
    # Another factorization of the desired ratio. Each edge receives a
    # four-outcome rational table and the live vertices are intersected.
    state={(1<<d)-1:F(1)}
    survive=[F(1)]*d
    for (i,j),ratio in R.items():
        u=ratio/cs[i,j] if ratio else F(0)
        g=F(1,2*max(1,ceil(u)))
        both=u*g*g
        table=[1-2*g+both,g-both,g-both,both]
        assert min(table)>=0 and sum(table)==1
        nxt={}
        for mask,weight in state.items():
            for k,w in enumerate(table):
                if w:
                    live=mask
                    if not k&1: live &= ~(1<<i)
                    if not k&2: live &= ~(1<<j)
                    nxt[live]=nxt.get(live,0)+weight*w
        state=nxt
        survive[i]*=g
        survive[j]*=g
    p=min(mean[i]*survive[i]/max(v[i] for v in raw) for i in range(d))/2
    mass=[F(0)]*(1<<d)
    for u,row in enumerate(raw):
        for mask,w in state.items():
            q=[p*row[j]/(mean[j]*survive[j]) if mask>>j&1 else 0 for j in range(d)]
            assert all(0<=x<=1 for x in q)
            for a in range(1<<d):
                atom=w*prod(q[j] if a>>j&1 else 1-q[j] for j in range(d))/P
                if atom:
                    mark={sites[j] for j in range(d) if a>>j&1}|{P}
                    assert all(F(2,5)<(F((2*u+1)*i,2*P)%1)<F(3,5) for i in mark)
                    assert sum(i+j==P for i in {0}|mark for j in {0}|mark)==2
                    mass[a]+=atom
    assert sum(mass)==1
    for i in range(d):
        assert sum(w for a,w in enumerate(mass) if a>>i&1)==p
    for i,j in pairs:
        assert sum(w for a,w in enumerate(mass) if a>>i&1 and a>>j&1)==p*p*R[i,j]
    print('prime-end phase gate model:',P,sites,'positive atoms',sum(w>0 for w in mass),'grid phases',P,'checked 4 singles and 6 pairs')

def run():
    check_slopes();check_transfer();check_anchor()
if __name__=='__main__':run()
