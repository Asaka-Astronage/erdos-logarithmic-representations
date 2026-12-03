"""Look for small counterexamples to strengthened versions of the shift lemmas."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path


def peak(a,b):
    return max(Counter(x+y for x in a for y in b).values(),default=0)


def weak(a):
    ordered=[x+y for x,y in combinations(a,2)]
    return len(ordered)==len(set(ordered))


def sidon(a):
    ordered=[x+y for x,y in combinations_with_replacement(a,2)]
    return len(ordered)==len(set(ordered))


def find_examples():
    result={}
    for width in range(2,13):
        for size in range(3,width+1):
            sets=[(0,*tail) for tail in combinations(range(1,width),size-1)]
            for i,a in enumerate(sets):
                for b in sets[i:]:
                    k=peak(a,b)
                    if k>3:
                        continue
                    signed=defaultdict(list)
                    unsigned=defaultdict(list)
                    for x,y in zip(a,b):
                        signed[y-x].append(x)
                        unsigned[abs(y-x)].append(x)
                    assert all(weak(row) for row in signed.values())
                    for key,t in (('absolute_shift',t) for t,row in unsigned.items() if not weak(row)):
                        result.setdefault(key,dict(A=a,B=b,K=k,absolute=t,points=unsigned[t]))
                    for key,t in (('weak_not_strong',t) for t,row in signed.items() if not sidon(row)):
                        result.setdefault(key,dict(A=a,B=b,K=k,signed=t,points=signed[t]))
                    if len(result)==2:
                        return result
    raise ValueError('no counterexample to the strengthened versions')


if __name__=='__main__':
    data=find_examples()
    starts=[0,10,30,40]
    a=[s+i for s in starts for i in (0,1)]
    assert not weak(starts)
    u=Counter(x+y for x,y in combinations_with_replacement(sorted(a),2))
    assert max(u.values())==4
    data['self_four']=dict(step=1,starts=starts,A=sorted(a),U=max(u.values()))
    cross=[0,1,3,4]
    assert not weak(cross) and peak(cross,cross)==4
    data['cross_four']=dict(A=cross,B=cross,K=4)
    a=[1,9]; b=[1,2]; X=3
    cut=[(x,y) for x,y in zip(a,b) if max(x,y)<=X]
    assert all(any(x+y==n for x in a for y in b) for n in (2,3))
    assert not any(x+y==3 for x,_ in cut for _,y in cut)
    data['both_endpoints_cut']=dict(A=a,B=b,X=X,sum_lost=3)
    Path('evidence/shift_hypotheses.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data))
