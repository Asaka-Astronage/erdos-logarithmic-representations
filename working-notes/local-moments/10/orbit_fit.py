"""Average atoms over each target stabilizer and eliminate global moment variables."""
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'05'))
from finite_rows import lift

def solve(m):
    units = [u for u in range(1,m) if gcd(u,m)==1]
    def move(mask,g):
        return sum(1 << (i*g%m) for i in range(m) if mask>>i&1)
    reps=sorted({gcd(s,m) for s in range(1,m)})
    coord=[1<<i for i in range(1,m)]
    adj={i:{(-i)%m,2*i%m,i*pow(2,-1,m)%m} for i in range(1,m)}
    coord += [(1<<i)|(1<<j) for i,j in combinations(range(1,m),2) if j not in adj[i]]
    orbit={c:min(move(c,u) for u in units) for c in coord}
    masks=[1]
    for j in range(1,m):
        bad=sum(1<<i for i in adj[j])
        masks += [a|(1<<j) for a in masks if not a&bad]
    masks=np.array(masks)
    books=[]
    for s in reps:
        group=[u for u in units if s*u%m==s]
        r=sum((masks>>j)&(masks>>((s-j)%m))&1 for j in range(m))
        legal=masks[(r>0)&(r<=2)]
        seen=set()
        pool=[]
        for a in legal:
            if a not in seen:
                images=sorted({move(int(a),g) for g in group})
                seen.update(images)
                pool.append(images[0])
        orbs={c:min(move(c,g) for g in group) for c in coord}
        books.append((group, np.array(pool), orbs))
    for cap in (900,2500,7500):
        rng=np.random.default_rng(3100+cap)
        pool=[rng.choice(aa,size=min(len(aa),cap),replace=False) for g,aa,cs in books]
        offsets=np.cumsum([0]+list(map(len,pool)))
        rows=[]; rhs=[]; origin={}
        for j,(group,_,orbs) in enumerate(books):
            def pad(vals):
                row=np.zeros(offsets[-1],dtype=np.int16)
                row[offsets[j]:offsets[j+1]]=vals
                return row
            # The unknown is the weight *per group element*, including fixed images.
            rows.append(pad(len(group))); rhs.append(Fraction(1))
            for c in sorted(set(orbs.values())):
                v=pad(sum(((pool[j]&move(c,g))==move(c,g)).astype(np.int16) for g in group))
                label=orbit[c]
                if label in origin:
                    rows.append(v-origin[label]); rhs.append(Fraction(0))
                else: origin[label]=v
        mat=np.array(rows)
        res=linprog(np.zeros(offsets[-1]),A_eq=csc_matrix(mat),b_eq=np.array(rhs,float),method='highs-ipm',
                    options={'time_limit':90})
        print(m,cap,mat.shape,res.message,flush=True)
        if not res.success: continue
        support=np.flatnonzero(res.x>1e-10)
        ww=lift(mat[:,support],rhs)
        laws={s:[] for s in reps}
        for col,w in zip(support,ww):
            j=int(np.searchsorted(offsets[1:],col,side='right'))
            a=int(pool[j][col-offsets[j]])
            for g in books[j][0]:
                laws[reps[j]].append([move(a,g),int(w)])
        Path(f'cycle{m}.json').write_text(json.dumps(dict(m=m,laws=laws),separators=(',',':'))+'\n')
        return True
if __name__=='__main__':
    for arg in sys.argv[1:]: solve(int(arg))
