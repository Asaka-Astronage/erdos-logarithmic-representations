"""Recount all singleton and pair moments for the three unit orbits modulo 25."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb,gcd
import json
from pathlib import Path

def verify_mod25():
    units={i for i in range(25) if gcd(i,25)==1}
    assert {u*s%25 for u in units for s in (0,1,5)}==set(range(25))
    for s in (0,1,5):
        u=(13*s)%25  # inverse of 2
        classes=defaultdict(Counter);probs={}; atoms=0
        for k,w in ((6,F(71,155)),(7,F(84,155))):
            for B in combinations(range(1,25),k):
                A={0,*B}
                r=sum((s-i)%25 in A for i in A)
                if s:
                    a=int(s in A);h=int(u in A)
                    if r!=2+h: continue
                    label=(k,a,h)
                    probs[label]=w*F(comb(22,k-a-h),comb(24,k))
                else:
                    if r not in (1,3):continue
                    label=(k,r)
                    probs[label]=w*(F(123,155) if r==3 else F(32,155))
                atoms+=1
                cnt=classes[label];cnt[()]+=1
                cnt.update((i,) for i in B);cnt.update(combinations(B,2))
        assert sum(probs.values())==1
        for d,p in ((1,F(169,620)),(2,F(41,620))):
            for tag in combinations(range(1,25),d):
                assert sum(probs[g]*F(c[tag],c[()]) for g,c in classes.items())==p
        print(f'mod 25 target {s}: {atoms} positive atoms, all 300 nonroot moments verified')
    q=json.loads(Path('cubic_9_24.json').read_text())['9']
    A={0,17}; mask=1<<16
    assert sum(9-i in A for i in A)==0 and sum((9-i)%25 in A for i in A)==1
    assert sum(w for c,w in q if mask&c==c)==-5476731483195
    print('mod 25 folding: target 9, {0,17}, cubic row value -5476731483195')
if __name__=='__main__':verify_mod25()
