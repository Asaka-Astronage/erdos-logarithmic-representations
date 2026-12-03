"""Check the isolated odd block using arbitrary products of allowed external cyclotomic factors."""
from functools import lru_cache
from math import gcd, lcm
from cyclotomic_repair import divisors, phi


def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def div(f,p):
    r=f.copy()
    q=[0]*(len(f)-len(p)+1)
    for i in reversed(range(len(q))):
        x=q[i]=r[i+len(p)-1]
        for j,y in enumerate(p):
            r[i+j]-=x*y
    assert not any(r)
    return q


@lru_cache(None)
def factor(t):
    r=[-1]+[0]*(t-1)+[1]
    for d in divisors(t):
        if d<t:
            r=div(r,factor(d))
    return r


count=negative=prefix=exception=0
for u in range(3,68,2):
    available = list(divisors(u)[1:])
    for mask in range(1,2**len(available)):
        us=[v for i,v in enumerate(available) if mask>>i & 1]
        if lcm(*us)!=u:
            continue
        r=[1]
        for v in us:
            r=mul(r,factor(2*v))
        co=div([1]+[0]*(u-1)+[1],r)
        assert sum(co)==2 and len(co)==u+2-len(r)
        negative+=min(co)<0
        for first_len in (u,u-1):
            w=mul([1]*first_len,co)
            next_start=2*u if first_len==u else 2*u-1
            assert sum(w)==2*first_len and next_start-len(w)==len(r)-1
            if first_len==u:prefix+=1
            else:exception+=1
        count+=1
print('Odd common periods through 67. Cyclotomic products, signed complements, full-prefix and shortened-prefix identities:',count,negative,prefix,exception)
for a in range(2,12):
    m=2**a
    g=m*m//2
    sparse=[]
    for l1 in divisors(g-1):
        if l1<=1:continue
        for l2 in divisors(g+1):
            if l2<=1:continue
            u=l1*l2
            if not (g-1<3*u and u<g-1):
                continue
            for sign in (-1,1):
                h=(g-1+sign*u)//2
                if h%2: continue
                d1=gcd(g-1,h//2)
                d2=gcd(g+1,h+1)
                assert (d1,d2)==(l1,l2)
                if d1+d2-2>=m:
                    sparse.append(h)
    assert len(set(sparse))==len(sparse)
    if m<=256:
        direct=[]
        for h in range(2,g-1,2):
            x,y=gcd(g-1,h//2),gcd(g+1,h+1)
            u=x*y
            if (min(x,y)>1 and u==abs(g-1-2*h) and 3*u>g-1 and x+y-2>=m):
                direct.append(h)
        assert sorted(sparse)==direct
    print(m,'necessary addresses left',len(sparse),'first',sorted(sparse)[:7])

def initial_complement(r,u):
    raw=[0]*u
    for i in range(u):
        raw[i]=1-sum(r[j]*raw[i-j] for j in range(1,min(i,len(r)-1)+1))
    return raw

matched=0
worst=0
for b,c in ((3,5),(5,7),(7,9),(9,11),(5,21),(9,25),(15,7),(21,25),(15,11)):
    assert gcd(b,c)==1
    bs=divisors(b)[1:]; cs=divisors(c)[1:]
    for ib in range(1,1<<len(bs)):
        for ic in range(1,1<<len(cs)):
            selected=[x for i,x in enumerate(bs) if ib>>i&1]+[x for i,x in enumerate(cs) if ic>>i&1]
            u=lcm(*selected)
            r=[1]
            for x in selected:
                r=mul(r,factor(2*x))
            raw=initial_complement(r,u)
            assert min(raw)<0
            worst=max(worst,next(i for i,n in enumerate(raw) if n<0)/u)
            matched+=1
print('Coprime odd families, both nonempty: prefixes tested',matched,'negative in every first period; latest first occurrence / odd period',round(worst,5))
