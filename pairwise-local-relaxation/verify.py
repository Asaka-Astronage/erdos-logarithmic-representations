"""Replay the finite witnesses, rational bounds and integer prefix census."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import gzip,json

ROOT=Path(__file__).resolve().parent

def load(name):
    with gzip.open(ROOT/name,'rt') as f:
        return json.load(f)

def baseline(nmax):
    b=[F(1),F(1)]
    while len(b)<=nmax:
        k=len(b)//2
        x=b[-1]*F(2*k-1,2*k)
        b.extend([x,x])
    return b

def tables(doc,b):
    h=doc['h'];sites=range(2,h+1)
    keys=[()]+[(i,) for i in sites]+list(combinations(sites,2))
    values=dict(zip(keys,map(F,doc['moments']),strict=True))
    assert values[()]==1
    p=b[:]
    for i in sites:p[i]=values[i,]
    def moment(i,j):
        if i==j:return p[i]
        return values.get((i,j),p[i]*p[j])
    return p,moment

def tally(law,last,check):
    mass=0;totals=Counter();seen=set()
    for mask,w in law:
        assert type(w) is int and w>0 and type(mask) is int and 0<=mask<1<<(last+1)
        assert mask not in seen;seen.add(mask)
        A={i for i in range(last+1) if mask & 2**i}
        assert {0,1}<=A
        check(A)
        mass+=w
        for i in A:totals[i,i]+=w
        for i,j in combinations(sorted(A),2):totals[i,j]+=w
    assert mass>0
    return mass,totals

def check_table(law,last,check,moment):
    mass,t=tally(law,last,check)
    for j in range(last+1):
        for i in range(j+1):
            v=moment(i,j)
            assert t[i,j]*v.denominator==mass*v.numerator,(i,j)
    return (last+1)*(last+2)//2

def ordered(A,s):
    return sum(i+j==s for i in A for j in A)

def finite(doc,end,b):
    p,moment=tables(doc,b)
    assert set(map(int,doc['rows']))==set(range(1,end+1))
    atoms=entries=0
    for n in range(1,end+1):
        def permitted(A):
            assert 1<=ordered(A,n)<=4
        law=doc['rows'][str(n)]
        entries+=check_table(law,n,permitted,moment);atoms+=len(law)
    print('Head',doc['h'],'targets 1..',end,'weighted atoms',atoms,'first/second entries',entries)
    return p,moment

def interface(doc,moment):
    B=F(1,5)
    def permitted(A):
        pairs=[i for i in range(8) if i in A and 8+i in A]
        if len(pairs)>=2:
            assert pairs==[0,1] and 16 not in A
    def required(i,j):
        if j<=7:return moment(i,j)
        if i==j:return B
        if i<=7:return B*moment(i,i)
        return B**2
    law=doc['interface']
    count=check_table(law,16,permitted,required)
    print('Head, eight mirrors, diagonal:',len(law),'atoms,',count,'moment entries')
    damaged=[r[:] for r in law];damaged[0][1]+=1
    try:check_table(damaged,16,permitted,required)
    except AssertionError:print('A unit alteration in the interface law was rejected.')
    else:raise AssertionError('negative control passed')

def sampled_budgets(doc,p):
    # Expand the thinning on the completed pairs of every interface atom.
    # Other mirror bits have no effect on the representation count.
    from itertools import product
    law=doc['interface'];total=sum(w for _,w in law)
    for n in (35,36,255,256):
        probs=Counter()
        half=p[n//2] if n%2==0 else F(0)
        for mask,w in law:
            selected={j for j in range(17) if (mask>>j)&1}
            pairs=[i for i in range(8) if {i,i+8}<=selected]
            chances=[5*p[n-i] for i in pairs]+[5*half if 16 in selected else F(0)]
            for bits in product((0,1),repeat=len(chances)):
                a=F(w,total)
                for bit,chance in zip(bits,chances):a*=chance if bit else 1-chance
                probs[sum(bits[:-1]),bits[-1]]+=a
        assert sum(probs.values())==1 and probs[2,1]==0
        assert probs[2,0]==p[n]*p[n-1]
        required=probs[0,0]
        allowed=sum(w for (d,h),w in probs.items() if 2*d+h<=2)
        V=sum(p[i]*p[n-i] for i in range(8,(n+1)//2))
        assert required<V<allowed
        mix=(V-required)/(allowed-required)
        assert (1-mix)*required+mix*allowed==V
    print('Exact thinning enumeration at 35, 36, 255, 256 passed.')

def allowed_edge(a,b,q):
    beta=F(1,3)
    if not 0<=q<F(1,2):return False
    if a+b>1:return False
    # Multiply conditional endpoint probabilities by (1-q)(1-2q).
    den=(1-q)*(1-2*q)
    low=lambda x:(x-q)*(1-2*q)-(1-x)*q*beta
    upper=(a+b-2*q)*(1-2*q)+(2-a-b)*q/beta
    return min(low(a),low(b))>=0 and upper<=den

def budgets(p,b):
    excess=sum(p[i]-b[i] for i in range(8))
    assert min(p[i]-b[i] for i in range(8))>=0 and excess>=F(1,2)
    print('Total excess of the eight head marginals:',excess)
    count=0
    for n in range(35,256):
        h=p[n//2] if n%2==0 else F(0)
        bs=p[n-7:n+1][::-1];assert max(h,*bs)<=F(1,5)
        d=sum(p[i]*bs[i] for i in range(8))
        edges=[(p[i],p[n-i]) for i in range(8,(n+1)//2)]
        V=sum(a*v for a,v in edges);assert V>0
        assert V==1-h*h/2-sum(b[i]*bs[i] for i in range(8))
        assert 1-d+bs[0]*bs[1]<=V<=1-bs[0]*bs[1]-h*sum(bs)
        for a,v in edges:
            assert allowed_edge(a,v,a*v/V),(n,a,v)
        count+=len(edges)
    print('Targets 35..255: mass bounds and',count,'matching edges exact.')
    assert b[128]<F(3,40) and b[249]<F(1,16) and b[8]<F(11,40)
    assert sum(b[:8])==F(35,8)
    assert 1-F(35,8*16)-F(3,40)**2/2>F(2,3)
    assert F(1,16)+2*F(1,16)<excess
    assert F(1,16)+16*F(3,40)<F(35,8)
    Q=F(1,30);beta=F(1,3)
    assert F(3,2)*F(11,40)*F(3,40)<Q
    assert F(3,2)*F(11,40)<F(5,12)
    assert F(5,12)*(1+beta/(1-2*Q))<1
    assert F(11,40)+F(3,40)+2*Q/(1-Q)*(1/(beta*(1-2*Q))-1)<1
    # sqrt(2t)+excess+1 <= 2 sqrt(t) for t>=9, proved at t=9 by squaring.
    assert (6-excess-1)**2>=18 and 6-excess-1>0
    assert all(l<=isqrt(4*(2*l-1)) for l in range(1,5))
    print('Uniform tail (n >= 256) and interval cut constants passed.')

def integer_tree():
    levels=[{0}];n=0
    while levels:
        n+=1;previous=levels;levels=[]
        for S in previous:
            before=sum(n-i in S for i in S)
            if 1<=before<=4:levels.append(S)
            if before+2<=4:levels.append(S|{n})
    assert n==56 and len(previous)==8
    print('Integer control: 8 prefixes at 55, none at 56.')

def main():
    b=baseline(256)
    d=load('start1.json.gz');assert d['h']==7
    p,mom=finite(d,34,b);interface(d,mom);sampled_budgets(d,p);budgets(p,b)
    integer_tree()


if __name__=='__main__':main()
