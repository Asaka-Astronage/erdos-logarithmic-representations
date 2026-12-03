"""Embed two opposite parity requirements at consecutive sums using eight mirror pairs."""
from collections import Counter
from itertools import combinations_with_replacement
from random import Random

def place(s):
    t=s+1
    rng=Random(s)
    for trial in range(40):
        sites={0}
        pairs=[]
        for target in [s]*4+[t]*4:
            candidates=list(range(s//3+1,(target+1)//2))
            rng.shuffle(candidates)
            for a in candidates:
                b=target-a
                if {a,b} & sites: continue
                enlarged=sites|{a,b}
                sums=Counter(u+v for u,v in combinations_with_replacement(enlarged,2))
                if all(c<=1 for u,c in sums.items() if u<=t and u not in (s,t)) and all(
                    sums[u]==sum(j==u for j,_,_ in pairs)+int(u==target) for u in (s,t)):
                    pairs.append((target,a,b))
                    sites=enlarged
                    break
            else: break
        if len(pairs)==8: return pairs
    return []

if __name__=='__main__':
    for s in [63,95,127,159,191,223,255,319,383,511,767,1023,1535,2047]:
        pairs=place(s)
        if pairs:
            print(pairs)
            break
