"""Verify the buffer count, shared neighboring labels, and variable-scale grouping."""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from random import Random

def buffer():
    # Offset of each tested target is chosen separately. No cofinite premise is used.
    universe=range(13);checks=success=discarded=0
    for mask in range(0,1<<13,7):
        E=[a for a in universe if mask>>a&1]
        sums=defaultdict(list)
        for a,b in combinations_with_replacement(E,2):sums[a+b].append((a,b))
        for threshold in (1,2,3):
            for D in (1,2,3):
                shifts=[i*(threshold+1) for i in range(D+1)]
                for n in range(8,25):
                    if sum(n-shifts[-1]-threshold<=b<=n for b in E)>D:continue
                    if not all(n-h in sums for h in shifts):continue
                    checks+=1
                    good=[(h,a,b) for h in shifts for a,b in sums[n-h] if a>=threshold]
                    assert good and all(a+(b+h)==n for h,a,b in good)
                    success+=any(h>0 for h,a,b in good)
                    discarded+=all(a<threshold for a,b in sums[n])
    print('buffer cases',checks,'cases with a working nonzero displacement',success,
          'unshifted strong representation absent',discarded)

def palette():
    rng=Random(1950)
    # The large common ratio avoids unintended coincidences between index blocks.
    D=3; C=6; q=7; R=211
    weights={(j,k):R**(j*q+k+1) for j in range(5) for k in range(q)}
    cap=[C*weights[i+1,q-1] for i in range(4)]
    cut=[R**(80+30*i) for i in range(5)]
    labels={p:h for h,p in enumerate(combinations_with_replacement(range(D),2),1)}
    samples=targets=outputs=crossed=removed=0
    for run in range(48):
        source=[]
        for i in range(1,4):
            # One component straddles the epoch boundary, one is internal.
            for base in (cut[i]-3*weights[i,4],cut[i]+50*cap[i]):
                gaps=(0,weights[i,rng.randrange(q)],3*weights[i,rng.randrange(q)])
                source+=list({base+g for g in gaps})
        source=sorted(set(source))
        epochs=lambda c:bisect_right(cut,c)-1
        parent={a:a for a in source}
        def find(a):
            while parent[a]!=a:a=parent[a]
            return a
        for a,b in combinations(source,2):
            if b-a<=8*cap[epochs(b)]:parent[find(a)]=find(b)
        comps=defaultdict(list)
        for a in source:comps[find(a)].append(a)
        assert all(len(G)<=D for G in comps.values())
        ranges={a:set() for a in source}; all_pts={}
        for roots in comps.values():
            crossed+=len({epochs(a) for a in roots})>1
            gaps=[b-a for a,b in combinations(roots,2)]
            bad={k for k,w in weights.items() if any(w<=4*g and g<=4*C*w for g in gaps)}
            removed+=len(bad)
            assert len(bad)<=len(gaps)
            for rank,a in enumerate(roots):
                for j in (epochs(a),epochs(a)+1):
                    for k in range(q):
                        if (j,k) in bad:continue
                        w=weights[j,k]
                        for (u,v),z in labels.items():
                            deltas=([z*w] if rank==u else [])+([-z*w] if rank==v else [])
                            for d in deltas:
                                out=a+d
                                if out in all_pts:assert all_pts[out]==(a,d,w)
                                ranges[a].add(d)
                                all_pts[out]=(a,d,w)
        order=sorted(all_pts)
        for u,v in zip(order,order[1:]):
            a,da,wa=all_pts[u];b,db,wb=all_pts[v]
            if find(a)==find(b):assert 4*(v-u)>=max(wa,wb)
            else:assert v-u>=6*max(cap[epochs(a)],cap[epochs(b)])
        for a,b in combinations_with_replacement(source,2):
            if abs(epochs(a)-epochs(b))<=1:
                assert any(-d in ranges[b] for d in ranges[a])
                targets+=1
        samples+=1;outputs+=len(order)
    print('epoch inputs',samples,'joint-label pair tests',targets,'total output points',outputs,
          'components crossing the boundary',crossed,'forbidden labels',removed)
if __name__=='__main__':buffer();palette()
