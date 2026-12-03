"""Recount matched cuts and positive differences on archived finite witnesses."""
from collections import Counter, defaultdict
from itertools import combinations
from fractions import Fraction
import json
from pathlib import Path
from random import Random

E=Path('evidence')


def read_pairs():
    pairs=set()
    files=list(E.glob('main_*.json'))+list(E.glob('rank_*.json'))
    for p in files:
        if not p.stat().st_size:
            continue
        data=json.loads(p.read_text())
        if not isinstance(data,dict) or data.get('K',4)>3 or not data.get('global'):
            continue
        for a,b in data['examples']:
            m=min(len(a),len(b))
            if m:
                pairs.add((tuple(a[:m]),tuple(b[:m])))
    return sorted(pairs)


def run():
    rng=Random(420026)
    stats=Counter()
    best=Fraction(0)
    for a,b in read_pairs():
        stats['distinct_stored_pairs']+=1
        full=Counter(x+y for x in a for y in b)
        if max(full.values())>3:
            raise AssertionError((a,b))
        orders={tuple(b),tuple(reversed(b))}
        for _ in range(2):
            shuffled=list(b)
            rng.shuffle(shuffled)
            orders.add(tuple(shuffled))
        for order in sorted(orders):
            stats['bijections']+=1
            fiber=defaultdict(list)
            for x,y in zip(a,order,strict=True):
                fiber[y-x].append(x)
            for f in fiber.values():
                pairs=list(combinations(f,2))
                assert len({x+y for x,y in pairs})==len(pairs)
                assert max(Counter(y-x for x,y in pairs).values(),default=0)<=2
            ends={max(0,i+off) for i in a+b for off in (-1,0,1)}
            for X in sorted(ends):
                retained=[(x,y) for x,y in zip(a,order,strict=True) if min(x,y)<=X]
                kept=Counter(x+y for x,_ in retained for _,y in retained if x+y<=X)
                assert kept=={n:v for n,v in full.items() if n<=X}
                stats['cuts']+=1
                stats['cuts_retaining_a_partner_above_X']+=any(max(x,y)>X for x,y in retained)
            for T in (2,3,7,16):
                total=0
                for f in fiber.values():
                    bins=defaultdict(int)
                    for x in f:
                        if x>0:
                            bins[(x-1)//T]+=1
                    total+=sum(v*(v-1)//2 for v in bins.values())
                bound=2*len(fiber)*(T-1)
                assert total<=bound
                best=max(best,Fraction(total,bound))
                stats['color_bin_budgets']+=1
    result=dict(stats)
    result['highest_budget_fraction']=[best.numerator,best.denominator]
    (E/'shift_prefix_audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)


if __name__=='__main__':
    run()
