"""Verify the two residue classes, interval columns and polynomial reconstruction for prime one-scar inputs."""
from collections import Counter
from pathlib import Path
import csv
from itertools import combinations

def verify(root):
    rows=0
    for p in (5,7,11,13,17,19):
        patterns=set()
        for r in csv.DictReader((root/f'defect_{p}_0_1.csv').open()):
            a,b=(tuple(map(int,r[x].split())) for x in ('P','Q'))
            h,d=int(r['holes']),int(r['duplicates'])
            assert a==tuple(range(p)) and len({x%p for x in b})==2
            shift=(h+d-a[-1])%(p*p)
            folded=Counter(b)+Counter((shift-x)%(p*p) for x in b)
            assert len(folded)==2*p and all(c==1 for c in folded.values())
            assert all(folded[i]==folded[(i+p)%(p*p)] for i in range(p*p))
            lifted={i:next(x for x in a if x%p==i) for i in range(p)}
            mins=tuple(min(x for x in b if x%p==r) for r in sorted({x%p for x in b}))
            roles=[tuple((lifted[(i-q)%p]+q-i)//p for q in mins) for i in range(p)]
            assert len({roles[i] for i in range(p) if i!=h%p})==1
            patterns.add(b)
            rows+=1
        assert len(patterns)==(p-1)*(p-2)
    print('prime cases',rows,'all folded partners two full fibres; all good rows have identical shifts')
    even=0
    for p in (5,7,11,13,17,19,23):
        for s in range(1,p):
            for z in range(p):
                # In the unequal-row branch each U_i is determined by the complete rows and their predecessors.
                b=(p-1)//2
                forced={}
                valid=True
                for j in range(p):
                    if j==z:continue
                    for idx,value in ((j,0 if j<s else b),((j-s)%p,b if j<s else 0)):
                        if idx in forced and forced[idx]!=value:valid=False
                        forced[idx]=value
                if not valid:continue
                u=forced[z]
                v=forced[(z-s)%p]+int(z<s)
                c=Counter([u+i for i in range(b+1)]+[v+i for i in range(b)])
                assert len(c)!=p-1
                even+=1
    print('complete-row constraints with a surviving exceptional row checked',even)
if __name__=='__main__':verify(Path('../20261130-2228_scout_et/figures/census'))
