"""Extract nonnegative implication rows from a trace; sum them to an integer cubic Farkas certificate."""
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import json
from verify_triples import truth_tables


def indicator(e):
    poly={():1}
    for lit in e:
        extra={}
        for c,v in poly.items():
            extra[tuple(sorted((*c,abs(lit))))]=v if lit>0 else -v
            if lit<0: extra[c]=v
        poly=extra
    return poly


def compile_proof(m,n):
    trace=json.loads(Path(f'cubic_3_{m}_{n}.json').read_text())
    trace=[(s,tuple(e)) for s,e in trace]
    tables={s:truth_tables(3,m,s) for s in set(s for s,_ in trace)}
    @lru_cache(maxsize=1600)
    def admissible(s,e):
        mask=tables[s][0]
        for lit in e:mask &= tables[s][1][lit]
        return mask
    coeff=Counter({len(trace)-1:1}); dual=defaultdict(Counter); steps=[]
    for i in reversed(range(len(trace))):
        if not coeff[i]:continue
        s,e=trace[i]; remaining=admissible(s,e)
        cand=[j for j,(_,v) in enumerate(trace[:i]) if max(map(abs,v))<=s]
        used=[]
        while remaining:
            j=max(cand,key=lambda k:(remaining & admissible(s,trace[k][1])).bit_count())
            covered=admissible(s,trace[j][1])
            assert remaining&covered
            remaining &= ~covered
            used.append(j);coeff[j]+=coeff[i]
        q=Counter()
        for j in used:q.update(indicator(trace[j][1]))
        q.subtract(indicator(e))
        for c,v in q.items():dual[s][c]+=coeff[i]*v
        steps.append([s,e,[trace[j][1] for j in used]])
    out={'steps':steps[::-1],'dual':{s:[[list(c),v] for c,v in poly.items() if v] for s,poly in dual.items()}}
    Path(f'farkas3_{m}_{n}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(m,n,'steps',len(steps),'terms',sum(map(len,out['dual'].values())))
if __name__=='__main__':
    compile_proof(4,16)
    compile_proof(5,20)
