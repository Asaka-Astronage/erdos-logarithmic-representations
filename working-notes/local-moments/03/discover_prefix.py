"""Search the head-length-48, at-most-two-tail-points model for (4,1,66)."""
from itertools import combinations
import json
from pathlib import Path
import warnings

import numpy as np
from scipy.optimize import OptimizeWarning, linprog
from scipy.sparse import coo_matrix

from recover_lift import export, recover


def find_support(nmax=66, head_end=48):
    source = Path('../02/trade_64.json')
    head = [set(A).intersection(range(head_end+1)) for A in json.loads(source.read_text())]
    variables = range(3+nmax-head_end)
    coordinates = [(i,) for i in variables]+list(combinations(variables,2))
    global_col = {c:i for i,c in enumerate(coordinates)}
    row_index, col_index, values, rhs = [], [], [], []
    columns = len(coordinates)
    starts = {}
    atoms = {}
    for n in range(head_end+1,nmax+1):
        available = range(n-head_end)
        tails = [sum(1<<j for j in v) for k in range(3) for v in combinations(available,k)]
        masks = (np.array(tails)[:,None]*8+np.arange(8)).ravel()
        d = 3+len(available)
        bits = ((masks[:,None]>>np.arange(d)) & 1).astype(np.int8)
        points = [np.array([i in A for A in head],dtype=np.int8)[masks%8]
                  if i<=head_end else bits[:,i-head_end+2] for i in range(n+1)]
        count = sum(points[i]*points[n-i] for i in range(n+1))
        good = (count>=1)&(count<=4)
        masks, bits = masks[good], bits[good]
        scope = [c for c in coordinates if max(c)<d]
        table = np.stack([np.ones(len(bits),dtype=np.int8)]+[
            bits[:,c[0]] if len(c)==1 else bits[:,c[0]]*bits[:,c[1]] for c in scope],axis=1)
        start_row = len(rhs)
        rhs.extend([1]+[0]*len(scope))
        for j,c in enumerate(scope,1):
            row_index.append(start_row+j)
            col_index.append(global_col[c])
            values.append(-1)
        i,j = table.nonzero()
        row_index.extend(start_row+j)
        col_index.extend(columns+i)
        values.extend([1]*len(i))
        starts[n] = columns
        atoms[n] = masks
        columns += len(masks)
    A = coo_matrix((values,(row_index,col_index)),shape=(len(rhs),columns)).tocsr()
    bounds = [((0.5**len(c),)*2 if max(c)<3 else (0,1)) for c in coordinates]
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore',category=OptimizeWarning,message='Unrecognized options')
        result = linprog(np.zeros(columns), A_eq=A, b_eq=rhs, bounds=bounds+[(0,None)]*(
            columns-len(bounds)), method='highs', options={'threads':1})
    if not result.success:
        raise RuntimeError(result.message)
    return {'N':nmax,'source':64,'free':list(range(head_end+1,nmax+1)),
            'laws':{str(n):[(int(mask),None) for j,mask in enumerate(masks)
                      if result.x[starts[n]+j]>1e-9] for n,masks in atoms.items()}}


if __name__=='__main__':
    import sys
    data = find_support()
    export(data,recover(data),sys.argv[1] if len(sys.argv)>1 else 'prefix66.json')
