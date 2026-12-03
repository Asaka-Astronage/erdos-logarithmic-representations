"""Translation-uniform column counts, pair energy and the Gram bound, with exact small models."""
from itertools import combinations
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from random import Random
import sys
sys.dont_write_bytecode=True
from check_dilation_directions import differences

rng=Random(303811)

def run(M,N,K):
    X=M*N;m=isqrt(M);s=isqrt(N)
    ks=rng.sample(range(X+1),min(M,28))
    ds=[differences(M,X,k,3) for k in ks]
    gram=[[len(a&b) for b in ds] for a in ds]
    rowmax=max(map(sum,gram));cases=offsets=0;lob=0;total=0
    # All toy templates are built from m low classes; integer rounding back uses at most 3*m.
    templates=[]
    for k in ks:
        base=rng.sample(range(M),m)
        A=sorted({(z+M*v)*X//(X+k) for z in base for v in rng.sample(range(N),s+1)})
        cols={((X+k)*a//X)%M for a in A}
        assert len(cols)<=3*m
        templates.append(A)
    for S in (rng.sample(range(2*X),m*(s+1)),templates[0],templates[1]):
        S=sorted(set(S))
        f=Counter(y-x for x,y in combinations(S,2));norm=sum(c*c for c in f.values())
        for b in (1,2,4):
            emp=F(0);lhs=0
            for k,A,D in zip(ks,templates,ds):
                # For b=1 optimize over every translation. Then greedily combine b offsets.
                R=set(S);matched=set();hs=[]
                for rep in range(b):
                    c=Counter(y-x for x in A for y in R)
                    if not c:break
                    h,num=c.most_common(1)[0];hs.append(h)
                    hit=R&{a+h for a in A}
                    assert len(hit)==num
                    matched|=hit;R-=hit
                rounded=Counter(((X+k)*y//X)%M for y in matched)
                cols=len({((X+k)*a//X)%M for a in A})
                B=2*b*cols
                assert len(rounded)<=B
                pairs=sum(v*(v-1)//2 for v in rounded.values())
                hits=sum(f[z] for z in D)
                assert F(len(matched)**2-B*len(matched),2*B)<=pairs<=hits
                lower=max(F(),F(len(matched)**2-B*len(matched),2*B))
                emp+=lower**2;lhs+=hits*hits
                total+=len(matched);lob+=bool(lower);cases+=1;offsets+=len(hs)
            assert emp<=lhs<=rowmax*norm
    print('M,N,directions',M,N,len(ks),'template comparisons',cases,'chosen offsets',offsets,
          'matched incidences',total,'positive collision lower bounds',lob,'Gram row max',rowmax)
if __name__=='__main__':
    for M,N in [(9,13),(25,9),(49,13),(25,31),(9,91)]:
        run(M,N,0)
