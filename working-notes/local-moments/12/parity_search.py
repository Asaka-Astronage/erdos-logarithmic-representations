"""Deterministic seeded search for a small two-row parity witness."""
from itertools import product
from random import Random


def find():
    rng = Random(34)
    labels = ((1,2),(-1,-2),(3,0),(1,-2),(-1,2),(3,0))
    for n in (48,60,72,84,96,120,180):
        for _ in range(6000):
            laws = [{0,n+1} for _ in range(8)]
            chosen = set()
            edges = []
            for k,(a,b) in enumerate(labels):
                s = n if k<3 else n+2
                candidates=[i for i in range(3,s//2,2) if not {i,s-i}&chosen]
                if not candidates:
                    break
                i=rng.choice(candidates)
                chosen.update((i,s-i))
                edges.append((i,s-i))
                for bits,A in enumerate(laws):
                    for j,f in ((i,a),(s-i,b)):
                        if f==0 or ((bits>>(abs(f)-1))&1)==int(f>0):
                            A.add(j)
            if len(edges)!=6:
                continue
            bad=[set(),set()]
            for bits,A in enumerate(laws):
                counts=[0]*(n+3)
                for i in A:
                    for j in A:
                        if i+j<=n+2:
                            counts[i+j]+=1
                for s in range(1,n+3):
                    if counts[s]>3 or (s>=n and not counts[s]):
                        bad[bits.bit_count()%2].add(s)
            if bad[0].isdisjoint(bad[1]):
                print(n,edges,sorted(bad[0]),sorted(bad[1]))
                return
    raise ValueError('no witness')


if __name__=='__main__':
    find()
