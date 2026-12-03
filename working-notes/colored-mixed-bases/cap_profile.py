"""Remove the self cap at fixed rank distance using the matching into a sum window."""

import argparse
from collections import Counter
from itertools import combinations_with_replacement
import json
from boundary_sat import pin_lower
from sat import validate
from sweep import E, read_run


def self_peak(side):
    counts = Counter(x+y for x,y in combinations_with_replacement(side, 2))
    return max(counts.values())


def compute(k,d,reuse):
    g=(k*(2*d+1)+1)//2
    label=f'{k}_{g}_{d}'
    depth=320 if (k,d) in ((2,2),(3,1)) else 510
    if (k,d)==(2,1):
        depth=360
    t=read_run('./tree',(k,g,d,depth,'global'),E/f'rank_{label}.json',reuse)
    p=read_run('./ranks',(k,g,d,depth,2400),E/f'pairrank_{label}.json',reuse)
    assert t['levels'][-1]==0 and not p['clipped'] and not p['stopped']
    assert t['best_T']==p['best_T'] and t['count']==len(t['examples'])==p['count']
    T=t['best_T']
    candidates=[]
    for a,b in t['examples']:
        validate(a,b,k,g,d,T,0,'global',False)
        candidates.append((max(self_peak(a),self_peak(b)),a,b))
    required,a,b=min(candidates)
    sat=pin_lower(k,required,d,T,[a,b])
    return dict(K=k,d=d,redundant_g=g,N=T+2,minimum_g=required,
                count=p['count'],integer_nodes=sum(t['levels']),rank_nodes=p['nodes'],witness=sat)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--reuse', action='store_true')
    opt=cli.parse_args()
    with (E/'cap_profile.jsonl').open('w',buffering=1) as out:
        for k,d in [(2,d) for d in range(1,7)]+[(3,1)]:
            row=compute(k,d,opt.reuse)
            out.write(json.dumps(row)+'\n')
            print(k,d,row['N'],row['minimum_g'],flush=True)
