"""Finite, ordered additive bases. All output is written under data/."""
import json
import math
import random
import re
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'data'
PREV = ROOT.parent / '20261129-0543_et_logbarrier' / 'results'
REFINE = ROOT.parent / '20261129-0701_et_logbarrier_r2' / 'results'
MIXED = ROOT.parent / '20261129-0543_et_bounded_gap' / 'evidence'


def counts(a, b, n, cyclic=False):
    sums = np.add.outer(a, b).ravel()
    if cyclic:
        sums %= n + 1
    return np.bincount(sums, minlength=(n + 1 if cyclic else 2*n + 1))


def digit_blocks(n, base, pattern):
    sides = [[0], [0]]
    place, j = 1, 0
    while place <= n:
        side = pattern[j % len(pattern)]
        sides[side] = [v + digit*place for digit in range(base) for v in sides[side]
                       if v + digit*place <= n]
        place *= base
        j += 1
    return [sorted(s) for s in sides]


def anneal(start, n, cyclic, seed, steps=2400):
    rnd = random.Random(seed)
    current = set(start)

    def evaluate(points):
        r = counts(sorted(points), sorted(points), n, cyclic)
        holes = int(np.count_nonzero(r[:n+1] == 0))
        peak = int(r.max())
        return r, holes, peak

    r, holes, peak = evaluate(current)
    assert not holes
    best = (peak, int(r @ r), sorted(current))
    cap = best[0] - 1

    def loss(r, holes, cap):
        excess = (r-cap).clip(min=0)
        return 7*holes + int(excess @ excess)

    cost = loss(r, holes, cap)
    for step in range(steps):
        if step % 600 == 0:
            current = set(best[2])
            r, holes, peak = evaluate(current)
            cap = best[0] - 1
            cost = loss(r, holes, cap)
        trial = current.copy()
        removable = sorted(trial if cyclic else trial-{0, 1})
        move = rnd.randrange(3)
        if move != 0 and removable:
            trial.remove(rnd.choice(removable))
        if move != 1:
            if holes and rnd.random() < .75:
                s = rnd.choice(np.flatnonzero(r[:n+1] == 0).tolist())
                candidates = [(s-a) % (n+1) for a in sorted(trial) if cyclic or a <= s]
                add = rnd.choice(candidates) if candidates else s
            else:
                add = rnd.randrange(n+1)
            trial.add(add)
        newr, newholes, newpeak = evaluate(trial)
        newcost = loss(newr, newholes, cap)
        if not newholes:
            best = min(best, (newpeak, int(newr @ newr), sorted(trial)))
        temp = 2.2 * (.06**((step % 600)/599))
        if newcost <= cost or rnd.random() < math.exp(-(newcost-cost)/temp):
            current, r, holes, cost = trial, newr, newholes, newcost
    return best[2]


def generate():
    records = []
    def add(label, family, n, a, b=None, cyclic=False, origin=''):
        a = sorted(set(map(int, a)))
        b = a if b is None else sorted(set(map(int, b)))
        assert a and b and min(a+b) >= 0 and max(a+b) <= n, label
        r = counts(a, b, n, cyclic)
        assert min(r[:n+1]) > 0, label
        records.append(dict(id=label, family=family, N=n, A=a, B=b,
                            cyclic=cyclic, source=origin))
        return records[-1]

    add('bcc-example', 'a', 41, [0,1,3,4,5,8,13,15,21,27,30,36,41],
        origin='BCC p.6 polynomial t')
    for path in [PREV/'frontier.txt', PREV/'frontier6_long.txt', PREV/'frontier7_long.txt']:
        for line in path.read_text().splitlines():
            match = re.search(r'cap=(\d+).*longest=(\d+) points=([\d,]+)', line)
            if match:
                cap, n, points = match.groups()
                add(f'front{cap}-{n}', 'a', int(n), points.split(','), origin=path.name)
    path=REFINE/'cap7_b.txt'
    line=path.read_text().splitlines()[0]
    n, points=re.search(r'end=(\d+) points=([\d,]+)',line).groups()
    add('shard7-'+n,'a',int(n),points.split(','),origin=path.name)
    for cap, seed in [(8,251),(9,311)]:
        path = REFINE / f'grow{cap}_{seed}.jsonl'
        rows = [json.loads(l) for l in path.read_text().splitlines()]
        best = max((r for r in rows if 'points' in r), key=lambda r:r['length'])
        add(f'grow{cap}', 'a', best['length'], best['points'], origin=path.name)
    # Keep a compact set of independently generated witnesses at common horizons.
    for n in [16,32,64,128,256,384,512,768,1024]:
        candidates = []
        for path in sorted(PREV.glob('*prefix*.jsonl')):
            for row in map(json.loads, path.read_text().splitlines()):
                if 2*row['n'] == n and 'points' in row:
                    candidates.append((row['objective'],len(row['points']),row['points'],path.name))
        for path in sorted(REFINE.glob(f'weighted_prefix_{n//2}_*.txt')):
            for line in path.read_text().splitlines():
                if line.startswith('FOUND ') and 'cost=0 points=' in line:
                    points = list(map(int,line.split('points=')[-1].split(',')))
                    candidates.append((int(counts(points,points,n).max()),len(points),points,path.name))
        if candidates:
            _, _, a, origin = min(candidates)
            add(f'archive{n}', 'a', n, a, origin=origin)
    source = next(row for row in records if row['id']=='archive1024')
    for n in [31,63,127,255,511,1023]:
        eligible = [row for row in records if row['family']=='a' and row['N']>=n]
        def truncated_score(row):
            a=[x for x in row['A'] if x<=n]
            return int(counts(a,a,n).max()),len(a),row['id']
        start = min(eligible,key=truncated_score)
        a = [x for x in start['A'] if x<=n]
        add(f'fixed{n}', 'a', n, [x for x in source['A'] if x<=n], origin='nested archive1024')
        for seed in [19,73]:
            add(f'anneal{n}-{seed}', 'a', n, anneal(a,n,False,seed),
                origin=f'anneal from {start["id"]}')
        fold = add(f'fold{n+1}', 'b-fold', n, a, cyclic=True, origin=start['id'])
        for seed in [19,73]:
            circle=add(f'circle{n+1}-{seed}', 'b-opt', n, anneal(fold['A'],n,True,seed),
                       cyclic=True, origin=fold['id'])
            target=int(counts(circle['A'],circle['A'],n,True).max())
            source_id=f'anneal{n}-{seed}'
            points=next(rec['A'] for rec in records if rec['id']==source_id).copy()
            order=list(range(n+1))
            random.Random(seed).shuffle(order)
            while int(counts(points,points,n).max())<target:
                candidates=[]
                for x in order:
                    if x in points:
                        continue
                    r=counts(points+[x],points+[x],n)
                    k=int(r.max())
                    if k==target:
                        candidates=[(k,x)]
                        break
                    if k<target:
                        candidates.append((k,x))
                if not candidates:
                    break
                best_k=max(v for v,_ in candidates)
                points.append(next(x for v,x in candidates if v==best_k))
            if int(counts(points,points,n).max())==target:
                add(f'match{n}-{seed}','a-capmatch',n,points,origin=source_id+' matched to '+circle['id'])
    for p in [11,13,19,29,43,61,101,149]:
        assert pow(2,(p-1)//2,p)==p-1
        m=p*p
        points={(x+p*((k*x*x)%p)+s)%m for x in range(p) for k in [3,4,6] for s in [0,-p]}
        add(f'curve{p}', 'b-curve', m-1, points, cyclic=True, origin=f'Tang–Chen Lemma 2; m={p}^2')
    for base, pattern, levels in [(2,(0,1),[6,8,10,12,14]),(2,(0,0,1,1),[8,12]),
                                   (3,(0,1),[4,6,8])]:
        for level in levels:
            n=base**level-1
            a,b=digit_blocks(n,base,pattern)
            suffix=f'{base}-{"".join(map(str,pattern))}-{level}'
            add('pair'+suffix,'c',n,a,b,origin='complementary digits')
            add('thin'+suffix,'d',n,set(a)|set(b),origin='Raikov–Stöhr digit basis')
    for path in sorted(MIXED.glob('witness_*.json')):
        row=json.loads(path.read_text())
        a,b,n=row['A'],row['B'],row['best']
        label=f'{row["K"]}-{row["d"]}'
        add('mixed'+label,'aux-mixed',n,a,b,origin=path.name)
        add('union'+label,'aux-union',n,set(a)|set(b),origin=path.name)
    for n in [255,1023,4095,16383]:
        rnd=random.Random(83)
        a=[j for j in range(n+1) if rnd.random()<min(1,2.1*math.sqrt(math.log(j+2)/(j+1)))]
        add(f'random{n}', 'wall-random', n, a, origin='independent c=2.1, seed=83')
    return records


if __name__ == '__main__':
    records=generate()
    (DATA/'sets.jsonl').write_text(''.join(json.dumps(r, ensure_ascii=False)+'\n' for r in records))
    print(f'{len(records)} witnesses')
