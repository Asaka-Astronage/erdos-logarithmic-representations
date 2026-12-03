"""Check the odd-modulus construction by enumerating the actual local distributions."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

def enumerate_laws(m):
    L=m-1; s=L//2; d=s-1
    F=lambda k:Fraction(d*k*(k-1),L*(L-1))+Fraction(k,L)-1
    low,high=3,s-1
    mix=F(high)/(F(high)-F(low))
    sizes={low:mix,high:1-mix}
    p=sum(w*Fraction(k,L) for k,w in sizes.items())
    q=sum(w*Fraction(k*(k-1),L*(L-1)) for k,w in sizes.items())
    assert d*q==1-p and 0<=s*q<=1
    coords=[(i,) for i in range(1,m)]+list(combinations(range(1,m),2))
    for n in range(m):
        for_k={}
        for k in sizes:
            buckets=Counter(); sample=[]
            for subset in combinations(range(1,m),k):
                A={0,*subset}
                r=sum((a+b)%m==n for a in A for b in A)
                if n==0:
                    if r not in (1,3):continue
                    tag=((r-1)//2,)
                else:
                    a=int(n in A); b=int((n*pow(2,-1,m))%m in A)
                    if r!=2+b:continue
                    tag=(a,b)
                sample.append((subset,tag))
                buckets[tag]+=1
            for subset,tag in sample:
                if n==0: mass=s*q if tag[0] else 1-s*q
                else: mass=Fraction(comb(L-2,k-sum(tag)),comb(L,k))
                for_k[subset]=sizes[k]*mass/buckets[tag]
        assert sum(for_k.values())==1
        # Accumulate the true first and second moments; common denominator keeps this fast.
        from math import lcm
        den=lcm(*(t.denominator for t in for_k.values()))
        totals=Counter()
        for A,t in for_k.items():
            w=int(t*den)
            for i in A:totals[(i,)]+=w
            for c in combinations(A,2):totals[c]+=w
        assert all(Fraction(totals[c],den)==(p if len(c)==1 else q) for c in coords)
    print('odd cyclic construction',m,'p',p,'q',q,'all targets checked')

if __name__=='__main__':
    for m in [13,15]:enumerate_laws(m)
