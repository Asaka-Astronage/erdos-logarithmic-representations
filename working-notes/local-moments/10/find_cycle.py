"""Choose orbit-invariant moments first and solve each representative row separately."""
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / '05'))
from finite_rows import lift

def find(m, candidates):
    assert m % 2 and m % 3
    points = range(1, m)
    graph = {tuple(sorted((i, j))) for i in points for j in (-i % m, 2*i % m)}
    masks = [1]
    for j in points:
        veto = sum(1 << i for i in range(1,j) if (i,j) in graph)
        masks += [mask | (1<<j) for mask in masks if not mask & veto]
    masks = np.array(masks)
    coords = [0]+[1<<i for i in points]+[(1<<i)|(1<<j) for i,j in combinations(points,2) if (i,j) not in graph]
    cc = np.array(coords)[:,None]
    reps = sorted({gcd(i,m) for i in points})
    for p in candidates:
        pair = (1-2*p)*2/(m-5)
        target = [Fraction(1)] + [p]*(m-1) + [pair]*(len(coords)-m)
        laws = {}
        for s in reps:
            count = sum((masks>>i)&(masks>>((s-i)%m))&1 for i in range(m))
            valid = masks[(count==1)|(count==2)]
            rng=np.random.default_rng(9200+s)
            for sample in [3000,10000,len(valid)]:
                pool = rng.choice(valid, size=min(sample,len(valid)),replace=False)
                mat = ((pool & cc)==cc).astype(np.int8)
                res = linprog(np.zeros(len(pool)), A_eq=csc_matrix(mat),b_eq=np.asarray(target,float),
                              method='highs-ipm',options={'time_limit':60})
                if res.success:
                    support=np.flatnonzero(res.x>1e-11)
                    weights=lift(mat[:,support],target)
                    laws[s]=[[int(mask),int(w)] for mask,w in zip(pool[support],weights) if w]
                    break
            print(m,p,pair,s,'exact' if s in laws else 'unresolved',len(laws.get(s,[])),flush=True)
            if s not in laws: break
        if len(laws)==len(reps):
            Path(f'cycle{m}.json').write_text(json.dumps(dict(m=m,p=str(p),q=str(pair),laws=laws),separators=(',',':'))+'\n')
            return

if __name__=='__main__':
    find(int(sys.argv[1]), [Fraction(a) for a in sys.argv[2:]])
