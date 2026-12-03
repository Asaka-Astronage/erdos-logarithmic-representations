"""Find a separating polynomial for the four residues 1..4 at the chosen Z/19 moments."""
from functools import reduce
from itertools import combinations
from math import gcd
from pathlib import Path
import json

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack


def main():
    m = 19
    masks = 2*np.arange(1 << (m-1)) + 1
    for s in range(1,5):
        count = sum((masks>>i)&(masks>>((s-i)%m))&1 for i in range(m))
        masks = masks[(count>=1) & (count<=3)]
    coords = [()]+[(i,) for i in range(1,m)]+list(combinations(range(1,m),2))
    bits = np.array([sum(1<<i for i in c) for c in coords])
    A = csr_matrix(((masks[:,None]&bits) == bits).astype(np.int64))
    rhs = np.array([49 if not c else 14 if len(c)==1 else 4 for c in coords])
    B = hstack((A,-A)).tocsr()
    upper = vstack((-B,csr_matrix(np.r_[rhs,-rhs][None,:])))
    res = linprog(np.ones(2*len(rhs)),A_ub=upper,b_ub=np.r_[np.zeros(len(masks)),-1],
                  method="highs")
    if not res.success:
        raise RuntimeError(res.message)
    raw = res.x[:len(rhs)]-res.x[len(rhs):]
    for scale in [100, 1000, 10000, 100000, 1000000]:
        approx = np.rint(scale*raw).astype(np.int64)
        approx[0] -= min(A @ approx)
        if rhs@approx<0:
            break
    else:
        raise ArithmeticError("integer rounding did not separate")
    common = reduce(gcd, map(int, approx))
    co = [int(v)//common for v in approx]
    assert min(A @ co)>=0 and rhs@co<0
    terms = [[list(c),v] for c,v in zip(coords,co) if v]
    Path('cycle19_cut.json').write_text(json.dumps(terms,separators=(',',':'))+'\n')
    print('columns, terms, 49*expectation',len(masks),len(terms),rhs@co)


if __name__ == '__main__':
    main()
