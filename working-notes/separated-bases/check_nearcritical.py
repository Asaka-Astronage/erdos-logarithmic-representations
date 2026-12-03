"""Test mass excess with unequal numbers of children and ordinary quotient carries."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil,cos,log,pi
from random import Random

def counts(points,q):
    c=Counter((x+y)%q for x in points for y in points)
    return [c[n] for n in range(q)]

def main():
    rng=Random(11162026)
    total=zero=positive=excess=unequal=0
    for _ in range(72):
        q=rng.randrange(3,9)
        vals=list(range(q))
        stages=[(q,vals,counts(vals,q))]
        factors=[]
        for n,k in ((3,2),(8,3),(5,2)):
            children={v:rng.sample(range(n),k-(rng.randrange(6)==0)) for v in vals}
            unequal+=len(set(map(len,children.values())))>1
            factors.append(max(Fraction(1),Fraction(max(map(len,children.values()))**2,n)))
            vals=[v+q*h for v,row in children.items() for h in row]
            q*=n
            stages.append((q,vals,counts(vals,q)))
        for i,(p,roots,base) in enumerate(stages[:-1]):
            inflation=Fraction(1)
            for j,(q,pts,r) in enumerate(stages[i+1:],i+1):
                inflation*=factors[j-1]
                L=q//p
                fibers={u:[(a-u)//p for a in pts if a%p==u] for u in roots}
                for h,m in enumerate(base):
                    desc=r[h::p]
                    mass=sum(desc)
                    assert mass<=L*m*inflation
                    computed=Counter()
                    for u,v in product(roots,repeat=2):
                        if (u+v)%p==h:
                            carry=(u+v-h)//p
                            for x in fibers[u]:
                                for y in fibers[v]:computed[(x+y+carry)%L]+=1
                    assert desc==[computed[n] for n in range(L)]
                    total+=1
                    if min(desc)>=m:
                        assert 0<=mass-L*m<=L*m*(inflation-1)
                        if m:
                            positive+=1
                            excess+=mass>L*m
                        else:zero+=1
    maxsum=0
    for z in (1/16,1/1024,1/65536):
        for k in range(1,2001):
            s=z/4;acc=0
            for _ in range(50):
                x=pi*k*s
                acc+=abs(1-cos(2*x))/x
                s/=2
            assert acc<16
            maxsum=max(maxsum,acc)
    print('parent/residue tests',total,'positive with all children at least parent',positive,
          'of which strictly positive excess',excess,'zero parents',zero,'unequal child layers',unequal)
    print('maximum dyadic multiplier sum on 6000 grids',round(maxsum,5))
if __name__=='__main__':main()
