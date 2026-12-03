"""Minimize the individual equations equating a local moment to its global value."""
import json
from cores import solve,write
from exact_laws import normalize

def run(K,M):
    with open(f'core_{K}_{M}.json') as f: data=json.load(f)
    T=data['targets'];C=list(map(tuple,data['moments']))
    q={int(n):row for n,row in data['dual'].items()}
    def support(rows):
        return {(n,tuple(c)) for n,row in rows.items() for c,w in row if c and w}
    inc=support(q)
    for e in sorted(inc):
        if e not in inc:continue
        ok,w=solve(K,M,T,C,inc-{e})
        if not ok:q=w;inc=support(q)
    proofs=[]
    for n,c in sorted(inc):
        final=inc-{(n,c)}
        ok,w=solve(K,M,T,C,final); assert ok
        laws=normalize({str(k):v for k,v in w.items()},C,final)
        proofs.append(dict(n=n,c=c,laws=laws))
    write(f'incidences_{K}_{M}.json',dict(K=K,M=M,N=data['N'],targets=T,dual=q,deletions=proofs))
    print(K,M,'incidences',len(inc),'scopes',len(T),'moments',len(C))

if __name__=='__main__':
    for K,M in [(2,2),(3,1)]:run(K,M)
