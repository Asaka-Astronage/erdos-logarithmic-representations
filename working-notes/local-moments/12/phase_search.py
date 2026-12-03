"""Find shared pair moments for several mirror-only phase rows; exact check in verify.py."""
import argparse
import json
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import block_diag, csc_matrix, hstack, vstack


def reps(mask, s):
    return sum((mask >> a) & (mask >> (s-a)) & 1 for a in range(s+1))


def phase_atoms(s):
    result = set()
    for u in range(s//2 + 1):
        eligible = sum(1 << i for i in range(1,s) if 2*s < 5*(i*u % s) < 3*s)
        a = eligible
        while a:
            if reps(a,s) == 2:
                result.add(1|a)
            a = (a-1) & eligible
    return sorted(result)


def compatible(mask, support, top):
    return mask & ((1 << (top+1))-1) in support


def search(targets, save=False):
    top = max(targets)
    phased = {s:set(phase_atoms(s)) for s in targets}
    if not all(phased.values()):
        return
    best = top+1
    terminal = phased[top]
    for a in terminal:
        if all(compatible(a,S,s) for s,S in phased.items()):
            r = [reps(a,s) for s in range(1,top+1)]
            if max(r)<=3:
                best = min(best,1+max((s for s,v in enumerate(r,1) if v==0),default=0))
    # Omit columns forced zero by any of the phase rows.
    coords = [1<<i for i in range(1,top+1)]
    coords += [(1<<i)|(1<<j) for i,j in combinations(range(1,top+1),2)]
    coords = [f for f in coords if all(any(a&f==f for a in S)
              for s,S in phased.items() if f < 1<<(s+1))]
    present = set(coords)
    branches = [1]
    row_atoms = []
    for s in range(1,top+1):
        bit = 1<<s
        if bit in present:
            allowed = 1|sum(1<<i for i in range(1,s) if bit|(1<<i) in present)
            branches += [a|bit for a in branches if a & ~allowed == 0]
        row_atoms.append([a for a in branches if (s not in phased or a in phased[s]) and reps(a,s)<=3])
    # The objective rewards coordinates that no simultaneous integer solution uses.
    starts = sorted({min(top,best-1),min(top,best)})
    for start in starts:
        if start<1 or min(targets)<start:
            continue
        blocks=[]; links=[]; used=[]; rhs=[]
        for s,atoms in enumerate(row_atoms,1):
            aa = np.array([a for a in atoms if s<start or reps(a,s)>0],dtype=np.int64)
            if not len(aa):
                break
            features = [f for f in coords if f<1<<(s+1)]
            q = np.array([0,*features])[:,None]
            blocks.append(csc_matrix((aa&q)==q))
            link = np.zeros((len(q),len(coords)),dtype=np.int8)
            for k,f in enumerate(features,1):
                link[k,coords.index(f)] = -1
            links.append(csc_matrix(link)); rhs.extend([1]+[0]*len(features)); used.append(aa)
        if len(used)<top:
            continue
        mat = hstack([vstack(links),block_diag(blocks)],format='csc')
        integer_union = set()
        for a in terminal:
            if all(compatible(a,S,s) for s,S in phased.items()):
                if all(int(s>=start)<=reps(a,s)<=3 for s in range(1,top+1)):
                    integer_union.update(f for f in coords if a&f==f)
        objective = np.zeros(mat.shape[1])
        for k,f in enumerate(coords):
            if f not in integer_union:
                objective[k] = -1
        ans = linprog(objective,A_eq=mat,b_eq=rhs,method='highs-ds',options={'time_limit':8})
        if not ans.success:
            continue
        off=len(coords); rows=[]
        for aa in used:
            vals=ans.x[off:off+len(aa)]; off+=len(aa)
            law=[(int(a),Fraction(float(v)).limit_denominator(10**6)) for a,v in zip(aa,vals) if v>1e-9]
            den=lcm(*(v.denominator for a,v in law))
            rows.append([[a,int(v*den)] for a,v in law])
        if save or start<best or (integer_union and ans.fun < -1e-6):
            print(targets,'M',start,'integer',best,'atoms',sum(map(len,rows)),'gap',-ans.fun,flush=True)
            if save:
                Path('phase_witness.json').write_text(json.dumps(dict(targets=targets,N=top,M=start,integer=best,rows=rows),separators=(',',':'))+'\n')
            return start<best or (bool(integer_union) and ans.fun < -1e-6)
        return False


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('targets',type=int,nargs='*')
    args=parser.parse_args()
    if args.targets:
        search(args.targets,True)
    else:
        for n in range(14,41):
            for s in range(7,n):
                if search([s,n]):
                    raise SystemExit
