"""Find two genuinely different phases for one pair of coprime targets."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd
import json
from pathlib import Path


def search():
    for n in range(16,36):
        midpoints={F(0),F(1)}
        for i in range(1,n+1):
            for j in range(i):
                midpoints.update((F(5*j+2,5*i),F(5*j+3,5*i)))
        cells=sorted(midpoints)
        found={}
        for a,b in zip(cells,cells[1:]):
            theta=(a+b)/2
            pts=[i for i in range(1,n+1) if F(2,5)<(i*theta)%1<F(3,5)]
            for k in range(4,min(8,len(pts))+1):
                for subset in combinations(pts,k):
                    if subset in found:continue
                    sums=[0]*(2*n+1)
                    for i in (0,*subset):
                        for j in (0,*subset):
                            sums[i+j]+=1
                    if max(sums)>3:continue
                    start=1+max(i for i,v in enumerate(sums[:n+1]) if not v)
                    if start+4>n or sums[n]!=2 or n in subset or (n%2==0 and n//2 in subset):continue
                    for s in range(start,n-1):
                        if gcd(n,s)>1 or s in subset or s%2==0 and s//2 in subset or sums[s]!=2:continue
                        for other,(ot,old_start,old_s) in found.items():
                            if old_s!=s:continue
                            union=set(subset)|set(other)
                            if not any(2*i in union for i in union):continue
                            doc=dict(M=max(old_start,start),N=n,S=[s,n],atoms=[
                                [other,[ot.numerator,ot.denominator]],
                                [subset,[theta.numerator,theta.denominator]]])
                            return doc
                        found[subset]=(theta,start,s)
    raise ArithmeticError('no example')

if __name__=='__main__':
    doc=search()
    for entry in doc['atoms']:
        points=entry[0]
        theta=next(F(a,b) for b in range(1,10*doc['N']+1) for a in range(1,b)
                   if all(F(2,5)<(i*F(a,b))%1<F(3,5) for i in points))
        entry[1]=[theta.numerator,theta.denominator]
    Path('phase_example.json').write_text(json.dumps(doc)+'\n')
    print(doc)
