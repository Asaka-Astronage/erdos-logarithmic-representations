from collections import Counter
from itertools import combinations
from pathlib import Path
import json
from cuts import U_mask, U_intervals, mask_from_intervals, nu_exact
from census import mask

def bitset(A,Q,t):
    v=mask(A,Q,t)
    assert v and v==U_mask(A,Q,t)==mask_from_intervals(U_intervals(A,Q,t))
    return v

rows=json.loads(Path(__file__).with_name('witnesses.json').read_text())
for w in rows:
    A=set(w['A']); N=w['N']; cap=w['K']
    assert len(A)==len(w['A']) and min(A)==0 and max(A)<=N
    counts=Counter(a+b for a in A for b in A)
    assert all(counts[i]>=1 for i in range(N+1)) and (cap is None or max(counts.values())<=cap)
    if 'T' in w:
        Q=w['Q']; T=w['T']
        assert len(T)==len(set(T)) and all(0<t<Q and t.bit_count()==1 and Q+t<=N for t in T)
        bits=[bitset(A,Q,t) for t in T]
        assert all(x&y==0 for x,y in combinations(bits,2))
    else:
        nus=[]
        for Q in range(w['Q0'],w['Q1']+1):
            ts=[1<<j for j in range(Q.bit_length()) if 1<<j<Q and Q+(1<<j)<=N]
            nus.append(nu_exact([bitset(A,Q,t) for t in ts])[0])
        assert w['nus']==nus
        print('row interval',cap,N,w['Q0'],w['Q1'],min(nus),max(nus))
for q in (68,75,77):
    w=next(r for r in rows if r.get('Q')==q and len(r.get('T',()))==6 and r['N']==q+32)
    print('six disjoint cut sets',q,w['N'],w['T'])
print('verified',len(rows),'distinct witness records')
