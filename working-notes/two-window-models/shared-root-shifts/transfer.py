"""Exact checks of two simultaneous row certificates on ordinary integer cuts."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

# Read the previous round's generator. -B prevents writes in that directory.
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent /
                       'independent-selection'))
from roots import cap_set


def finite_cuts(n, seeds):
    stats = Counter()
    for seed in range(seeds):
        points, sums = cap_set(n,seed)
        by_block = defaultdict(list)
        width = max(2,n//8)
        for t in range(n,2*n):
            if sums[t]!=4:
                continue
            block = (t-n)//width
            a = n+width*block
            b = min(2*n,a+width)
            roots = tuple(sorted(w for w in points if w>t//2 and t-w in points))
            if min(roots)<b//2+1 or max(roots)>a or max(t-w for w in roots)>=a//2+1:
                continue
            moves = defaultdict(set)
            for w in roots:
                for v in points:
                    if v>w and 2*(t//2+1)<=t+v-w<4*(t//2+1):
                        moves[v-w].add(w)
            for d,h in combinations(sorted(d for d,v in moves.items() if len(v)>=2),2):
                if len(moves[d]&moves[h])<2:
                    continue
                by_block[a,b,len(moves[d]),len(moves[h])].append((t,d,h,roots))
        for (a,b,m1,m2), certificates in by_block.items():
            # f_i come from any donors in the same interior block.
            f1={t+d for t,d,h,w in certificates}
            f2={t+h for t,d,h,w in certificates}
            stats['records'] += len(certificates)
            for t,d,h,roots in certificates:
                via_gap={f-d for f in f1 if f+(h-d) in f2 and a<=f-d<b}
                direct={s for s in range(a,b) if s+d in f1 and s+h in f2}
                assert via_gap==direct and t in direct
                stats['simultaneous'] += len(direct)
                stats['other_receiver'] += len(direct-{t})
                stats['other_true4'] += sum(sums[s]==4 for s in direct-{t})
                for s in direct:
                    L=s//2+1
                    high={p for p in points if L<=p<4*L}
                    low={s-w for w in roots}
                    assert set(roots)<=high and all(0<=x<L for x in low)
                    for shift,bound in ((d,m1),(h,m2)):
                        f=s+shift
                        if not 2*L<=f<4*L:
                            continue
                        hh=sum(x<f-x and f-x in high for x in high)
                        mixed=sum(f-x in high for x in low)
                        assert mixed<=bound and hh+bound<=4
                        assert hh+mixed==sum(x<f-x and f-x in high|low for x in high|low)
                        stats['row_checks'] += 1
    print('integer cuts',n,seeds,dict(stats))


def affine_system(n,q,slope,intercept):
    rng=Random(n+slope)
    possible=[d for d in range(2,n) if d<(slope*d+intercept)%q<n]
    rng.shuffle(possible)
    receivers=list(range(n+n//4,n+n//2))
    rng.shuffle(receivers)
    donors=[]
    f1,f2=set(),set()
    for t,d in zip(receivers,possible):
        h=(slope*d+intercept)%q
        if t+d in f1 or t+h in f2:
            continue
        donors.append((t,d,h))
        f1.add(t+d)
        f2.add(t+h)
    S={t for t,d,h in donors}
    marked={d for t,d,h in donors}
    direct={(s,d,s+d,s+h) for s in S for _,d,h in donors if s+d in f1 and s+h in f2}
    # Independent reconstruction from the two differently marked destinations.
    from_rows=set()
    for u,v in product(f1,f2):
        # u=s+d, v=s+slope*d+intercept.
        d=(v-u-intercept)*pow(slope-1,-1,q)%q
        s=(u-d)%q
        if s in S and d in marked:
            from_rows.add((s,d,u,v))
    assert from_rows==direct and len(direct)>=len(donors)
    print('affine system',n,q,slope,intercept,'diagonals',len(S),
          'distinct gaps',len({h-d for t,d,h in donors}),'solutions',len(direct))


def weighted_lines():
    # Cross-energy bound with field coefficients, including steep lines.
    q=11
    count=0
    for mask in range(1,1<<7):
        points=[i for i in range(7) if mask>>i&1]
        m=len(points)
        sums=Counter((x+y)%q for x in points for y in points)
        energy=sum(k*k for k in sums.values())
        for slope in range(2,q):
            idx=Counter((z-y-slope*(v-y))%q for y,v,z in product(points,repeat=3))
            assert max(idx.values())**2 <= m*energy
            count+=1
    print('weighted three-point inequalities',count)



def last_occurrences():
    counts=Counter()
    n=8
    for mask in range(1<<14):
        points={j for j in range(14) if mask & (1<<j)}
        pair_sums=Counter(x+y for x,y in combinations(sorted(points),2))
        if max(pair_sums.values(),default=0)>4:
            continue
        counts['sets']+=1
        diffs=Counter(y-x for x,y in combinations(sorted(points),2))
        roots_by_t={}
        for t in range(n,2*n):
            if pair_sums[t]!=4:
                continue
            roots=sorted(y for y in points if 2*y>t and t-y in points)
            moves=Counter(z-y for y in roots for z in points if z>y)
            selected=sorted(d for d,m in moves.items() if m>=2)
            if len(selected)!=2:
                continue
            counts['exactly_two']+=1
            roots_by_t[t]=roots
            for y,z in combinations(roots,2):
                assert sum(v>y and v+z-y in points for v in points)<=2
            d,h=selected
            common={y for y in roots if y+d in points and y+h in points}
            counts['same_pair']+=len(common)>=2
            counts['one_common_root']+=len(common)==1
            counts['disjoint']+=not common
        for cut in (2,3,4,5):
            exc=sum(any(diffs[z-y]>cut for y,z in combinations(roots,2))
                    for roots in roots_by_t.values())
            assert exc<=3*sum(b for b in diffs.values() if b>cut)
    print('small cut rank bounds',dict(counts))

if __name__=='__main__':
    last_occurrences()
    for n in (64,128,256):
        finite_cuts(n,80)
    affine_system(200,3203,2,3)
    affine_system(400,6421,159,17)
    weighted_lines()
