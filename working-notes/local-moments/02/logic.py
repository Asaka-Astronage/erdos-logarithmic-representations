"""Generate and trim exact implications between zero-probability events."""
import json
from itertools import combinations,product
from collections import Counter,defaultdict
from pathlib import Path

def prove(K,M,N):
    events=[(i*s,) for i in range(1,N+1) for s in (-1,1)]
    events += [(i*s,j*t) for i,j in combinations(range(1,N+1),2) for s,t in product((-1,1),repeat=2)]
    deriv={}; order=[]
    for n in range(1,N+1):
        allbits=(1<<(1<<n))-1
        # The bits of an integer encode the truth set of an event over all masks.
        active=[e for e in events if max(map(abs,e))<=n]
        base={i:(((1<<(1<<(i-1)))-1)<<(1<<(i-1)))*(allbits//((1<<(1<<i))-1)) for i in range(1,n+1)}
        masks={():allbits}
        for e in active:
            b=allbits
            for i in e: b &= base[i] if i>0 else (allbits^base[-i])
            masks[e]=b
        good=0
        for m in range(1<<n):
            S={0}|{i for i in range(1,n+1) if m>>(i-1)&1}
            r=sum(n-i in S for i in S)
            if (n<M or r>0) and r<=K: good |= 1<<m
        old=[e for e in order if e in masks]
        live=good
        for e in old: live &= ~masks[e]
        for e in ([()] if not live else [v for v in active if v not in deriv and not (live&masks[v])]):
            rem=good&masks[e]; used=[]
            while rem:
                best=max(old,key=lambda v:(rem&masks[v]).bit_count())
                assert rem&masks[best]
                used.append(best); rem &= ~masks[best]
            deriv[e]=(n,used); order.append(e)
        if () in deriv: break
    if () not in deriv: return
    coeff=Counter({():1}); lines=[]; q=defaultdict(Counter)
    def indicator(e):
        poly={():1}
        for v in e:
            new=Counter()
            for c,w in poly.items():
                if v<0: new[c]+=w
                new[tuple(sorted(c+(abs(v),)))]+=w*(1 if v>0 else -1)
            poly=new
        return poly
    for e in reversed(order):
        if not coeff[e]: continue
        n,used=deriv[e]
        lines.append((n,e,used))
        terms=Counter()
        terms.subtract(indicator(e))
        for v in used:
            coeff[v]+=coeff[e]; terms.update(indicator(v))
        for c,w in terms.items(): q[n][c]+=w*coeff[e]
    out={n:[[list(c),w] for c,w in poly.items() if w] for n,poly in q.items()}
    Path(f'logic_{K}_{M}.json').write_text(json.dumps({'K':K,'M':M,'N':N,'steps':lines[::-1],'dual':out},separators=(',',':'))+'\n')
    print(K,M,'steps',len(lines),'targets',sorted(q),'moments',len({tuple(c) for row in out.values() for c,w in row if c}),'largest',max(abs(w) for row in out.values() for c,w in row))
if __name__=='__main__':
    for v in [(2,2,10),(3,1,13)]: prove(*v)
