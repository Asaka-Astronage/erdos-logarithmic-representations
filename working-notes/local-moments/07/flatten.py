"""Eliminate conditional laws and support implications to obtain one ordinary cubic Farkas vector."""
from collections import Counter
from fractions import Fraction
from math import gcd,lcm
from pathlib import Path
import json
import numpy as np
from conditional import getrows

def add(p,c,w):
    p[c]+=w
    if not p[c]: del p[c]

def indicator(mask,value):
    free=mask^value; t=free
    while True:
        yield t|value, (-1)**t.bit_count()
        if not t: break
        t=(t-1)&free

def add_event(p,mask,value,mult):
    for c,w in indicator(mask,value): add(p,c,w*mult)

def flatten_branch(tag):
    doc=json.loads(Path(f'branch_9_24_{tag}.json').read_text())
    b,j,m,n=(doc[k] for k in ('b','j','m','n'))
    fixed=doc.get('fixed',[])
    pools=dict(getrows(m,n,j,b,fixed)); history=[]
    for s,mask,value in doc['steps']:
        deleted={}
        for t,a in pools.items():
            if t<mask.bit_length(): continue
            bad=(a&mask)==value
            if bad.any():
                assert t!=s
                deleted[t]=a[bad]
                pools[t]=a[~bad]
        if deleted: history.append((s,mask,value,deleted))
    q={s:Counter() for s in pools}
    if 'empty' in doc: q[doc['empty']][0]=-1
    else:
        for s,row in doc['dual']: q[s]=Counter({int(c):w for c,w in row.items()})
    const=sum(row[0] for row in q.values())
    for s,mask,value,deleted in reversed(history):
        for t,atoms in deleted.items():
            # Fast evaluation when an earlier deduction has large integer weights.
            p=q[t]
            score=np.zeros(len(atoms),dtype=object if sum(abs(w) for w in p.values())>=2**60 else np.int64)
            for c,w in p.items(): score[(atoms&c)==c]+=w
            delta=max(0,-int(score.min()))
            if delta:
                add_event(q[t],mask,value,delta)
                add_event(q[s],mask,value,-delta)
    out={s:Counter() for s in range(1,n+1)}
    debts=Counter()
    for s,p in q.items():
        guard=1<<(j-1)
        for c,w in p.items():
            if b==0: add(out[s],c,w)
            add(out[s],c|guard,(1 if b else -1)*w)
        bound=sum(abs(w) for w in p.values())
        if not bound: continue
        # Restore atoms excluded by unconditional fixed literals and Schur triples.
        for i,val in fixed:
            assert val==0 and i<=s
            add(out[s],1<<(i-1),bound);debts[i]+=bound
        for k in range(3,s+1):
            for a in range(1,(k+1)//2):
                c=(1<<(a-1))|(1<<(k-a-1))|(1<<(k-1))
                add(out[s],c,bound);add(out[k],c,-bound)
    return out,debts,-const

def main():
    proof={}; final={i:Counter() for i in range(1,25)}
    for tag in ('1_1','2_1_-1','3_1_-1','4_0_-1_-2_-3','4_1_-1_-2_-3'):
        j,b=map(int,tag.split('_')[:2])
        rows,debts,den=flatten_branch(tag)
        assert den>0
        for i,amount in debts.items():
            for s,p in proof[i].items():
                for c,w in p.items(): add(rows[s],c,w*amount)
        for p in rows.values():
            for c in list(p): p[c]=Fraction(p[c],den)
        if j<4: proof[j]=rows
        else:
            for s,p in rows.items():
                for c,w in p.items(): add(final[s],c,w)
    den=lcm(*(w.denominator for p in final.values() for w in p.values()))
    rows={s:{c:int(w*den) for c,w in p.items()} for s,p in final.items()}
    g=gcd(*(w for p in rows.values() for w in p.values()))
    cert={s:sorted([c,w//g] for c,w in p.items() if w) for s,p in rows.items() if p}
    Path('cubic_9_24.json').write_text(json.dumps(cert,separators=(',',':'))+'\n')
    print('terms',sum(map(len,cert.values())),'constant',-den//g,'largest coefficient bits',max(abs(w).bit_length() for row in cert.values() for c,w in row))
if __name__=='__main__': main()
