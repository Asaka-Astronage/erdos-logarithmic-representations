"""Compare increasing the self cap vs increasing the cross cap at fixed rank."""
import argparse
import json
from pathlib import Path
from sweep import read_run, E
from sat import validate
from boundary_sat import run_case


def main(max_d):
    out=[]
    for d in range(max_d+1):
        cap=360
        pair=read_run('./ranks',(2,3,d,cap,900),E/f'pairrank_2_3_{d}.json',True)
        t=read_run('./tree',(2,3,d,cap,'global'),E/f'rank_2_3_{d}.json',True)
        v=read_run('./events',(2,3,cap,0,d),E/f'checkrank_2_3_{d}.json',True)
        assert t['levels'][-1]==0 and not any((pair['stopped'],pair['clipped'],v['clipped']))
        assert t['best_T']==pair['best_T']==v['maximum'] and t['count']==pair['count']
        assert sum(1+(a!=b) for a,b in t['examples'])==v['ordered_count']
        T=t['best_T']
        for a,b in t['examples']:
            validate(a,b,2,3,d,T,0,'global',False)
        H=next(i for i,count in enumerate(t['levels']) if not count)-1
        result=run_case(2,3,d,T,H,T==H,[pair['A'],pair['B']])
        out.append(result)
        print(d,T+2,H+2,t['count'],flush=True)
    (E/'tradeoff.jsonl').write_text(''.join(json.dumps(v)+'\n' for v in out))


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--max-d',type=int,default=6)
    main(cli.parse_args().max_d)
