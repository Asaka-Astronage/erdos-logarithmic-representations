"""Exact small translation ensembles and saturation of sparse, unrestricted masks."""
from collections import Counter
import itertools
import json
from math import prod
import random

def exact():
    stages=[(4,(4,6),2),(16,(16,19,23),4),(64,(64,68,75,79,85),12)]
    cur=(128,130,137,140,148,157,160,169,179,188)
    for n in (153,160,182,192,200,214,231,245):
        lists=[]
        for X,A,t in stages:
            options=[sum(n-y-u in cur for y in A) for u in range(t)]
            lists.append(options)
        counts=Counter(sum(v>0 for v in vals) for vals in itertools.product(*lists))
        means=[sum(v>0 for v in opts)/len(opts) for opts in lists]
        total=prod(len(opts) for opts in lists)
        for m in range(1,4):
            probability=sum(y for x,y in counts.items() if x>=m)/total
            upper=sum(prod(means[i] for i in combo) for combo in itertools.combinations(range(3),m))
            assert probability<=upper+1e-12
        print(json.dumps(dict(model='translations',n=n,realizations=total,group_means=means,
                              active_counts=counts)))

def rotate(bits,k,n):
    return ((bits<<k)|(bits>>(n-k)))&((1<<n)-1)

def masks():
    rand=random.Random(92107)
    for N in (17,31,53,89):
        sizes=[int(.62**(i+1)*N) for i in range(4)]
        for trial in range(3):
            sets=[sum(1<<x for x in rand.sample(range(N),l)) for l in sizes]
            best=4;best_shift=None
            for b in range(N):
                B=rotate(sets[1],b,N); ab=sets[0]&B
                for c in range(N):
                    C=rotate(sets[2],c,N); ac=sets[0]&C; bc=B&C
                    double=ab|ac|bc; triple=ab&C
                    for d in range(N):
                        D=rotate(sets[3],d,N)
                        m=4 if triple&D else (3 if triple or double&D else (2 if double or (sets[0]|B|C)&D else 1))
                        if m<best:best=m;best_shift=[0,b,c,d]
                        if best==2:break
                    if best==2:break
                if best==2:break
            print(json.dumps(dict(model='masks',N=N,sizes=sizes,trial=trial,minimax=best,shifts=best_shift)),flush=True)
if __name__=='__main__':exact();masks()
