"""Find all cyclic rows at modulus 19 on sampled allowed columns."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import warnings
import sys

import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import csr_matrix
from finite_rows import lift


def main(w):
    m, p = 19, F(2, 7)
    rng = np.random.default_rng(503)
    masks = 1 + 2*np.arange(1 << (m-1))
    allowed = []
    for s in range(m):
        diag = s * pow(2,-1,m) % m
        count = (masks >> diag) & 1
        for i in range(m):
            j = (s-i) % m
            if i < j:
                count += 2 * ((masks>>i) & (masks>>j) & 1)
        allowed.append((count>=1) & (count<=3))
    coords = [0]+[1<<i for i in range(1,m)]+[(1<<i)|(1<<j) for i,j in combinations(range(1,m),2)]
    rhs = [F(1)]+[p]*(m-1)+[p*p]*((m-1)*(m-2)//2)
    laws = {}
    for s in range(m):
        candidates = masks[np.logical_and.reduce([allowed[(s-i)%m] for i in range(w)])]
        for limit in [3000,12000,len(candidates)]:
            subset = rng.choice(candidates, min(len(candidates),limit),replace=False)
            bits = np.array(coords)[:,None]
            A = ((bits & subset) == bits).astype(np.int8)
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", OptimizeWarning)
                lp = linprog(np.zeros(len(subset)), A_eq=csr_matrix(A), b_eq=np.array(rhs,float),
                             method="highs-ipm",options={"threads":1})
            if lp.success:
                pos = lp.x>1e-10
                weights = lift(A[:,pos],rhs)
                laws[s] = [[int(k),int(v)] for k,v in zip(subset[pos],weights) if v]
                break
        print(s,len(laws.get(s,[])),flush=True)
        if s not in laws:
            return
    Path(f"cycle19_w{w}.json").write_text(json.dumps(laws,separators=(',',':'))+'\n')


if __name__ == "__main__":
    main(int(sys.argv[1]))
