"""Exhaust small one-step witnesses, including repeated translations and all local templates."""
import itertools, json
from collections import Counter
def run(b,cyclic):
    n=b*b
    def add(x,y):
        if cyclic:return (x+y)%n
        return (x+y)%b+b*((x//b+y//b)%b)
    trials=0;ratios={}
    for rest in itertools.combinations(range(1,n),b-1):
        template=(0,*rest)
        r=Counter(add(x,y) for x in template for y in template)
        tables=[[0]*n for _ in range(n)]
        for h in range(n):
            for t,count in r.items():tables[h][add(t,h)]=count
        for m in range(1,b+1):
            for tails in itertools.combinations_with_replacement(range(n),m-1):
                shifts=(0,*tails);d=sum(v*v for v in Counter(shifts).values())
                Y=list(map(sum,zip(*(tables[x] for x in shifts))))
                assert sum(Y)==m*n
                V=sum((z-m)**2 for z in Y)
                # Sharp weighted-Cauchy version with denominator d-m^2/n.
                assert V*(n*d-m*m)>=(b*d-m*m)**2*n
                if m<=b//2: assert 4*V>=n*m
                key=str(m);old=ratios.get(key);v=V
                if old is None or v<old[0]:ratios[key]=[v,list(template),list(shifts)]
                trials+=1
    return dict(b=b,group='cyclic' if cyclic else 'vector',tests=trials,minimum_variance_times_order=ratios)
if __name__=='__main__':
    for b in [2,3]:
        for cyclic in [False,True]:print(json.dumps(run(b,cyclic),separators=(',',':')))
