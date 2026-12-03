"""Fixed-horizon CNF, decoded witnesses, and a relaxed upper-bound instance."""
import argparse
import itertools
import json
import subprocess
import tempfile
from collections import Counter
from pathlib import Path


class CNF:
    def __init__(self):
        self.variables = 0
        self.clauses = []

    def var(self):
        self.variables += 1
        return self.variables

    def add(self, *clause):
        self.clauses.append(clause)

    def pair(self, a, b):
        if a == b:
            return a
        y = self.var()
        self.add(-y, a)
        self.add(-y, b)
        self.add(-a, -b, y)
        return y

    def cap(self, xs, k):
        if len(xs) <= k:
            return
        # At least j true values in previous positions forces previous[j-1].
        previous = []
        for x in xs:
            if len(previous) == k:
                self.add(-x, -previous[-1])
            row = [self.var() for _ in range(min(k, len(previous)+1))]
            self.add(-x, row[0])
            for i, p in enumerate(previous):
                self.add(-p, row[i])
                if i+1 < len(row):
                    self.add(-p, -x, row[i+1])
            previous = row

    def prefix_counts(self, xs):
        # Row t, entry j encodes count(xs[:t+1]) >= j+1 in both directions.
        rows = []
        previous = []
        for x in xs:
            row = []
            for i in range(len(previous)+1):
                old = previous[i:i+1]
                lower = previous[i-1:i] if i else []
                out = self.var()
                if old:
                    self.add(-old[0], out)
                self.add(-x, *[-v for v in lower], out)
                self.add(-out, *old, x)
                if lower:
                    self.add(-out, *old, *lower)
                row.append(out)
            rows.append(row)
            previous = row
        return rows

    def write(self, path):
        with path.open('w') as f:
            f.write(f'p cnf {self.variables} {len(self.clauses)}\n')
            for c in self.clauses:
                f.write(' '.join(map(str, (*c, 0)))+'\n')


def encode(K, g, d, T, start, mode, relaxed, minimum=None):
    cnf = CNF()
    hi = T if relaxed else T+1
    A, B = ([cnf.var() for _ in range(hi+1)] for _ in range(2))
    required = []
    if minimum is not None:
        assert start <= minimum <= T and mode == 'global' and not relaxed
        required = [cnf.var() for _ in range(T+1)]
        cnf.add(required[minimum])
        for i in range(1,T+1):
            cnf.add(-required[i],required[i-1])
        for i in range(1,hi+1):
            cnf.add(-A[i],required[i-1])
            cnf.add(-B[i],required[i-1])
    if d == 0:
        for a, b in zip(A, B):
            cnf.add(-a, b)
            cnf.add(-b, a)
    elif d > 0:
        left, right = cnf.prefix_counts(A), cnf.prefix_counts(B)
        for i in range(hi+1):
            if relaxed and i+d>hi:
                break
            j = min(i+d, hi)
            for small, large in ((left,right),(right,left)):
                for threshold, source in enumerate(small[i]):
                    cnf.add(-source, large[j][threshold])
    for n in range(2*hi+1):
        covered = start<=n<=T
        if mode == 'local' and not covered:
            continue
        indices = range(max(0,n-hi), min(n,hi)+1)
        cross = [cnf.pair(A[i],B[n-i]) for i in indices]
        if covered:
            cnf.add(*([-required[n]] if required else []), *cross)
        cnf.cap(cross,K)
        for side in (A,B):
            cnf.cap([cnf.pair(side[i],side[n-i]) for i in indices if i<n-i or (i==n-i and mode!='distinct')],g)
    return cnf, A, B


def validate(a,b,K,g,d,T,start,mode,relaxed):
    end = T if relaxed else T+1
    assert a == sorted(set(a)) and b == sorted(set(b))
    assert all(0<=i<=end for i in a+b)
    cross = Counter(x+y for x in a for y in b)
    assert all(cross[i] for i in range(start,T+1))
    self_pairs = itertools.combinations if mode=='distinct' else itertools.combinations_with_replacement
    for counts, cap in [(cross,K), *((Counter(x+y for x,y in self_pairs(side,2)),g) for side in (a,b))]:
        assert all(v<=cap for i,v in counts.items() if mode!='local' or start<=i<=T)
    if d>=0:
        assert all(abs(x-y)<=d for x,y in zip(a,b))
        if relaxed:
            assert all(i+d>end for i in a[len(b):]+b[len(a):])
        else:
            assert len(a)==len(b)


def solve(K,g,d,T,start=0,mode='global',relaxed=False,seconds=10):
    f,A,B = encode(K,g,d,T,start,mode,relaxed)
    with tempfile.TemporaryDirectory(dir='.') as tmp:
        path=Path(tmp)/'instance.cnf'
        f.write(path)
        p=subprocess.run(['cadical','-q','--modelalllits=true','-t',str(seconds),str(path)], capture_output=True,text=True)
    row=dict(K=K,g=g,d=d,T=T,start=start,mode=mode,relaxed=relaxed,seconds=seconds,
             variables=f.variables,clauses=len(f.clauses))
    if p.returncode==10:
        model={int(lit) for line in p.stdout.splitlines() if line.startswith('v ') for lit in line.split()[1:]}
        assert all(any(lit in model for lit in clause) for clause in f.clauses)
        assert all((x in model) != (-x in model) for x in range(1,f.variables+1))
        a,b=([i for i,x in enumerate(side) if x in model] for side in (A,B))
        validate(a,b,K,g,d,T,start,mode,relaxed)
        row.update(status='SAT',A=a,B=b)
    elif p.returncode==20:
        row['status']='UNSAT'
    elif p.returncode==0 and ('UNKNOWN' in p.stdout or 'TIME LIMIT' in p.stdout):
        row['status']='UNKNOWN'
    else:
        raise RuntimeError((p.returncode,p.stderr,p.stdout[-1000:]))
    return row


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ('K','g','d','T'):
        p.add_argument(arg,type=int)
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--mode',choices=['global','local','distinct'],default='global')
    p.add_argument('--relaxed',action='store_true')
    p.add_argument('--seconds',type=int,default=10)
    p.add_argument('--dimacs',type=Path)
    args=vars(p.parse_args())
    path=args.pop('dimacs')
    if path:
        args.pop('seconds')
        encode(**args)[0].write(path)
    else:
        print(json.dumps(solve(**args)))
