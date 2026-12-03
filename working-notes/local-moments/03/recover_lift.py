"""Recover a rational basic law by lifting integer residuals, then verify every row."""
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path
import json
import sys
import numpy as np
from scipy.linalg import qr, lu_factor, lu_solve
from scipy.sparse import csr_matrix


def recover(data):
    free = data['free']
    support = {int(n):[m for m,w in rows] for n,rows in data['laws'].items()}
    columns = [(n,m) for n,atoms in support.items() for m in atoms]
    positions = {c:i for i,c in enumerate(columns)}
    rows, rhs, owner = [], [], {}
    for n, atoms in support.items():
        d = 3+sum(v<=n for v in free)
        for c in [(), *((i,) for i in range(d)), *combinations(range(d), 2)]:
            mask = sum(1<<i for i in c)
            row = np.zeros(len(columns), dtype=np.int8)
            for m in atoms:
                if m & mask == mask:
                    row[positions[n,m]] = 1
            if not c or max(c)<3:
                rhs.append(4//(2**len(c)))
            elif c in owner:
                row -= owner[c]
                rhs.append(0)
            else:
                owner[c] = row
                continue
            rows.append(row)
    A = np.array(rows)
    b = np.array(rhs, dtype=np.int64)
    m = len(columns)
    _, r, idx = qr(A.T.astype(float), mode='economic', pivoting=True)
    if min(abs(np.diag(r))) < 1e-8:
        raise ArithmeticError('dependent positive support')
    B = A[idx[:m]]
    lu = lu_factor(B.astype(float))
    sparse = csr_matrix(B, dtype=np.int64)
    residual = b[idx[:m]].copy()
    base = 2**18
    y = np.zeros(m,dtype=object)
    power = 1
    for k in range(1,101):
        digits = np.rint(base*lu_solve(lu,residual)).astype(np.int64)
        y = base*y+digits
        residual = base*residual-sparse@digits
        power *= base
        bound = 1<<(9*k-3)
        sample = list(range(0,m,max(1,m//18)))
        den = lcm(*(F(int(y[i]),power).limit_denominator(bound).denominator for i in sample))
        if den.bit_length() > 9*k: continue
        den = lcm(*(F(int(v),power).limit_denominator(bound).denominator for v in y))
        if den.bit_length() > 9*k: continue
        nums = [(int(v)*den+power//2)//power for v in y]
        if min(nums)<0: continue
        if not np.array_equal(A.astype(object)@np.array(nums,dtype=object), b.astype(object)*den):
            continue
        print('exact rows, columns, denominator, lift rounds',len(rows),m,den,k,flush=True)
        return {n:[(mask,nums[positions[n,mask]]) for mask in atoms if nums[positions[n,mask]]]
                for n,atoms in support.items()}
    raise ArithmeticError('no exact solution recovered')


def export(data, laws, destination):
    nmax = data['N']
    free = data['free']
    source = Path('../02')/('trade_%d.json'%data['source'])
    head = [set(a).difference(free) for a in json.loads(source.read_text())]
    output = {}
    for n in range(1,nmax+1):
        if n < free[0]:
            for parity in (0,1):
                active = [m for m in range(8) if m.bit_count()%2 == parity]
                if all(1<=sum(n-i in head[m] for i in head[m])<=4 for m in active):
                    law = [(m,1) for m in active]
                    break
            else: raise ValueError(n)
        else:
            law = laws[min(k for k in laws if k>=n)]
        projected = {}
        for mask,w in law:
            A = head[mask%8].union(v for j,v in enumerate(free,3) if mask>>j&1)
            points = sum(1<<i for i in A if i<=n)
            projected[points] = projected.get(points,0)+w
        output[n] = sorted(projected.items())
    Path(destination).write_text(json.dumps(output,separators=(',',':'))+'\n')


if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text())
    export(data,recover(data),sys.argv[2])
