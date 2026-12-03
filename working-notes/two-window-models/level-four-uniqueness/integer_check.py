"""Build and verify a small ordinary-integer section with two genuine root moves."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from random import Random
import argparse
from geometry import BLOCK, FULL, TARGET, Stage, centers


def old_section(stage, cap):
    colors, pts, recs = {}, set(), []
    for rec in stage.records():
        row = rec[3]
        if any(colors.get(a % (stage.q+1), (i,a)) != (i,a) for i,a in enumerate(row)):
            continue
        trial = pts.union(row)
        if all(stage.correct_moves(r, trial) for r in recs+[rec]):
            pts = trial
            recs.append(rec)
            colors.update({a % (stage.q+1):(i,a) for i,a in enumerate(row)})
            if len(recs) == cap:
                break
    return recs


def construct(k, one, seed, cap, target_count):
    stage = Stage(k, one)
    old_records = old_section(stage, cap)
    m, q, unit = stage.m, stage.q, 64*stage.m
    values, candidates = centers(one)
    rng = Random(seed)
    data = []
    bands = [set() for _ in values]
    for t,d,e,row in old_records:
        new = tuple(a-stage.centers[i]*stage.W+values[i]*unit for i,a in enumerate(row))
        rec = (TARGET*unit+t% m, 11*4540*unit+d%m, 11*5716*unit+e%m, new)
        data.append(rec)
        for band,y in zip(bands,new):
            band.add(y)
    targets = data[:target_count]
    line = stage.trace_one
    level = [stage.trace(next(iter(b)) % m) for b in bands[:20]]
    det_level = {i:(-level[4+i])%m if i<4 else 0 for i in candidates}
    # Do not retain a spurious point that the one-line test explicitly exempts.
    for i in candidates:
        if i == 20:
            continue
        for t,_,_,row in targets:
            bad = {w for w in bands[i] if w not in row[:4] and
                   (t-w+det_level[i]) % m in line_set_or_scalar(stage)}
            if any(w in r[3] for r in targets for w in bad):
                return None
            bands[i].difference_update(bad)
    base = set.union(*bands[:20])
    used_rays = {z % (q+1) for z in base}
    unused = [a for a in line if a % (q+1) not in used_rays]
    rng.shuffle(unused)
    blocker = set(unused[:int(.56*len(unused))])
    detector_pool = set(unused)-blocker
    # The finite example may share detector rays across different bands.
    # The ordinary integer cap is therefore checked below without a color assumption.
    for t,d,e,row in targets:
        blocker = {a for a in blocker if (t-a+det_level[20]) % m not in line_set_or_scalar(stage)}
    for a in blocker:
        bands[20].update(BLOCK*unit+a+j*m for j in range(4))
    points = base | bands[20]
    # Delete all blocker images causing an extra multiple move for selected records.
    banned = set()
    for t,d,e,row in targets:
        pairs = defaultdict(list)
        for w in row[:4]:
            for p in points:
                if p>w:
                    pairs[p-w].append(p)
        for h,arr in pairs.items():
            if len(arr)>1:
                banned.update(p for p in arr if p in bands[20])
    blocker = {a for a in blocker if all(BLOCK*unit+a+j*m not in banned for j in range(4))}
    bands[20] = {BLOCK*unit+a+j*m for a in blocker for j in range(4)}
    points = base | bands[20]
    blocksums = {(a+b)%m:a+b+3*m for a,b in combinations(sorted(blocker),2)}
    # To keep (A), precompute which shifts from each target already return a root.
    occupied = [Counter(p-w for w in r[3][:4] for p in points if p>w) for r in targets]
    def addable(y):
        return all(all(h<=0 or h not in used for h in (y-w for w in rec[3][:4]))
                   for rec,used in zip(targets,occupied))
    def add(y, band):
        points.add(y)
        bands[band].add(y)
        for rec,used in zip(targets,occupied):
            used.update(y-w for w in rec[3][:4] if y>w)

    remaining = []
    for idx,i in enumerate(candidates):
        # Each x requires a detector whose sum with x has the four complementary pairs.
        needed = {t-w for t,_,_,row in targets for w in bands[i] if w not in row[:4]}
        orig_needed = len(needed)
        bi = 21+idx
        h = det_level[i]
        options = defaultdict(set)
        for x in needed:
            for c in detector_pool:
                foff = blocksums.get((x+h+c)%m)
                if foff is not None:
                    y = FULL*unit+foff-x
                    assert y%m == (c+h)%m
                    options[y].add(x)
        taken = set()
        while needed:
            best, hits = None, set()
            for y,xs in options.items():
                if y%m in taken:
                    continue
                now = xs & needed
                if len(now)>len(hits) and addable(y):
                    best, hits = y, now
            if best is None:
                break
            add(best, bi)
            taken.add(best%m)
            needed -= hits
        remaining.append((i,orig_needed,len(needed)))
    return stage, bands, targets, remaining, len(data)


def line_set_or_scalar(stage):
    if not hasattr(stage,'allowed_exponents'):
        stage.allowed_exponents = set(stage.trace_one) | {0}
    return stage.allowed_exponents


def verify(result):
    stage, bands, targets, remaining, source_count = result
    pts = sorted(set.union(*bands))
    U, diagonals = Counter(a+b for a,b in combinations(pts,2)), {2*a for a in pts}
    max_r = max(max(2*v+(n in diagonals) for n,v in U.items()),1)
    print('sources',source_count,'bands',list(map(len,bands)),
          'points',len(pts),'max_ordered',max_r,
          'offered_and_uncovered_by_band',remaining)
    assert max_r==8
    for t,d,e,row in targets:
        L = t//2+1
        high = [p for p in pts if L<=p<4*L]
        roots = [p for p in high if p<=t]
        assert U[t]==4 and stage.correct_moves((t,d,e,row), set(pts))
        hh = Counter(a+b for a,b in combinations(high,2) if 2*L<=a+b<4*L)
        assert hh[t+d]==hh[t+e]==2 and U[t+d]==U[t+e]==4
        point_set = set(pts)
        assert {w for w in row[:4] if w+d in point_set} == {row[0],row[1]}
        assert {w for w in row[:4] if w+e in point_set} == {row[0],row[stage.last]}
        arrivals = {w:{t-w+p for p in high if 2*L<=t-w+p<4*L} for w in roots}
        conflicts = {w:sum(hh[n]==4 for n in arr) for w,arr in arrivals.items()}
        safe = [w for w in roots if conflicts[w]==0]
        def fits(ws, include_four):
            counts = Counter(n for w in ws for n in arrivals[w])
            return all(v+hh[n]<=4 or (not include_four and hh[n]==4)
                       for n,v in counts.items())
        full_solutions = sum(fits(ws,True) for ws in combinations(safe,4))
        # Enumerate a Cartesian subfamily for the lower bound with four-rows omitted.
        # Only intersections of two or more arrival lists can break the cap there.
        def passes_three(ws):
            seen, collisions = set(), set()
            for w in ws:
                collisions.update(seen & arrivals[w])
                seen.update(arrivals[w])
            return all(hh[n]==4 or hh[n]+sum(n in arrivals[w] for w in ws)<=4
                       for n in collisions)
        count3 = sum(passes_three(ws) for ws in product(*[sorted(b) for b in bands[:4]]))
        wrong = [conflicts[w] for w in roots if w not in row[:4]]
        print('t',t,'d1',d,'d2',e,'roots',len(roots),'four_rows',sum(x==4 for x in hh.values()),
              'safe_single_roots',len(safe),'full_quartets',full_solutions,
              'root_band_quartets_passing_3',count3,
              'min_four_row_hits_per_wrong_root',min(wrong))
        if t == targets[0][0]:
            w = next(w for w in roots if w not in row[:4] and conflicts[w])
            x = t-w
            f = min(n for n in arrivals[w] if hh[n]==4)
            high_set = set(high)
            old_pairs = [(a,f-a) for a in high if a<f-a and f-a in high_set]
            assert len(old_pairs)==4 and f-x in high_set and x<L
            print('example_wrong_low',x,'row',f,'four_high_pairs',old_pairs,
                  'fifth_pair',(x,f-x))
        assert fits(row[:4],True)
        if all(misses == 0 for _,_,misses in remaining):
            assert set(safe) == set(row[:4]) and full_solutions == 1
    return remaining


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--k',type=int,default=9)
    p.add_argument('--shared',choices=(1,2),type=int,default=1)
    p.add_argument('--seed',type=int,default=14)
    p.add_argument('--records',type=int,default=4)
    p.add_argument('--targets',type=int,default=1)
    args = p.parse_args()
    print('parameters',vars(args))
    result = construct(args.k,args.shared==1,args.seed,args.records,args.targets)
    assert result is not None
    verify(result)
