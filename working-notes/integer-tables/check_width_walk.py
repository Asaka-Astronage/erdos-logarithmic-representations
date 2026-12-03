"""Count holes by interval endpoints and self sums by anti-diagonals of the shared table."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import sqrt
from random import Random

def trial(q,full,rng):
    u=q**5; v=q**3; m=q*u; l=m*u; n=m*m
    residues=[rng.randrange(u)]
    for i in range(1,m):
        delta=rng.randrange(u) if not rng.randrange(q*q) else rng.randint(-v,v)
        residues.append((residues[-1]+delta)%u)
    tail=sum(abs(x-y) for x,y in zip(residues,residues[1:]))
    p=round((sqrt(2)-1)*q)
    counts=[]
    for blocks,width in ((q,n),(p,round((sqrt(2)-1)*n))):
        # Ordered intervals of length u from P+[0,u).
        missing=0;end=0
        for j in range(blocks):
            for i in range(m):
                start=j*l+i*u+residues[i]
                if start>=width:break
                missing+=max(0,start-end)
                end=max(end,min(width,start+u))
        missing+=width-end
        extra=m*blocks*u-(width-missing)
        assert max(missing,extra)<=blocks*(tail+3*u)+abs(width-blocks*l)
        counts.append((missing,extra))
    diagonals=range(2*m-1) if full else sorted(set(rng.randrange(2*m-1) for _ in range(75)))
    max_cyclic=0
    for s in diagonals:
        values=Counter((residues[i]+residues[s-i])%u for i in range(max(0,s-m+1),min(m-1,s)+1))
        max_cyclic=max(max_cyclic,max(values.values()))
    if full:
        table=[i*u+x for i,x in enumerate(residues)]
        peak=max(Counter(x+y for x in table for y in table).values())
        assert peak<=2*max_cyclic
    else:
        peak='sampled diagonals'
    return m,counts,tail,max_cyclic,peak

def renewal_test():
    n=8; steps=(-1,0,1)
    probabilities=[Fraction(1,3)]*3
    starts=0
    for u in (4,5,6,7):
        h={0:Fraction(1)}; hreturn=[]
        for i in range(n):
            h={j:sum(w*h.get((j-z)%u,0) for z,w in zip(steps,probabilities)) for j in range(u)}
            hreturn.append(h[0])
        a=Fraction(1,u)
        excess=sum(max(0,x-a) for x in hreturn)
        for r in range(1,5):
            # Exact ordered visits from an initial zero versus the sum over gap compositions.
            from itertools import combinations
            actual=0
            for gaps in combinations(range(1,n+1),r):
                term=Fraction(1); old=0
                for j in gaps:term*=hreturn[j-old-1]; old=j
                actual+=term
            from math import comb, factorial
            bound=sum(comb(r,l)*(n*a)**l/Fraction(factorial(l))*excess**(r-l) for l in range(r+1))
            assert actual<=bound
            starts+=1
    return starts

if __name__=='__main__':
    rng=Random(12010601)
    for q in (2,3,5):
        print('q',q,'side, (holes,extra) for both widths, variation, diagonal peak, ordinary peak:',
              trial(q,q<5,rng))
    print('Exact rational renewal moment bounds:',renewal_test())
