"""Can four mixed centres cover all normal gaps, or hit each exactly once?"""
from itertools import combinations
import subprocess
from cyclic import digits


def instance(p, pos, neg):
    d = digits(p)
    m = p*(p-1)
    diff = {(x-y) % m:(i+1,j+1) for i,x in enumerate(d) for j,y in enumerate(d) if i != j}
    assert len(diff) == len(d)*(len(d)-1)
    normal = {(x+y+a+b) % m for i,x in enumerate(d) for y in d[i:] for a in pos for b in pos}
    normal.update((a+b-x-y) % m for i,x in enumerate(d) for y in d[i:] for a in neg for b in neg)
    centres = sorted({(a+b) % m for a in pos for b in neg})
    assert len(centres) == 4
    return [[diff[(n-c) % m] for c in centres if (n-c) % m in diff]
            for n in range(m) if n not in normal]


def cnf(p, targets, exact):
    clauses = []
    # Each oriented pair is true precisely when the first vertex is red and the second blue.
    pairs = {}
    for edges in targets:
        hits = []
        for x,y in edges:
            if (x,y) not in pairs:
                v = p+len(pairs)
                pairs[x,y] = v
                clauses.extend([[-v,x],[-v,-y],[v,-x,y]])
            hits.append(pairs[x,y])
        clauses.append(hits)
        if exact:
            clauses.extend([[-a,-b] for a,b in combinations(hits,2)])
    header = f'p cnf {p-1+len(pairs)} {len(clauses)}\n'
    return header+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)


def solve(solver, data, targets, exact):
    try:
        r = subprocess.run([solver,'-q'],input=data,text=True,capture_output=True,timeout=10)
    except subprocess.TimeoutExpired:
        return 'TIMEOUT'
    if r.returncode == 20:
        return 'UNSAT'
    if r.returncode != 10:
        raise RuntimeError((r.returncode,r.stderr,r.stdout[:500]))
    true = {int(v) for line in r.stdout.splitlines() if line.startswith('v ')
            for v in line.split()[1:] if int(v)>0}
    levels = [sum(x in true and y not in true for x,y in edges) for edges in targets]
    assert all(k == 1 if exact else k >= 1 for k in levels)
    return 'SAT'


if __name__ == '__main__':
    for p in (19,43,83,167,251,503):
        for pos,neg in [((0,1),(0,3)),((0,2),(1,7))]:
            targets = instance(p,pos,neg)
            results = []
            for exact in (False, True):
                data = cnf(p,targets,exact)
                answers = [solve(s,data,targets,exact) for s in ('kissat','cadical')]
                assert not {'SAT','UNSAT'} <= set(answers)
                results.append('/'.join(answers))
            print(p,pos,neg,'normal gaps',len(targets),'cover',results[0],
                  'exactly one',results[1],flush=True)
