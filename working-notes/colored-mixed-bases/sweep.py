"""Reproduce the global maxima and every integer-d rank profile, using two trees."""
import argparse
import json
import subprocess
from pathlib import Path

E = Path('evidence')
# Bounds merely stop runaway tests. A run must prove that it never hit the cutoff.
cases = [(1,g,0,5*g*g+1) for g in range(1,7)] + [
    (2,1,0,24),(3,1,0,24),(4,1,0,24),(12,1,0,24),(2,2,0,124)]
cases += [(2,2,start,260) for start in (1,2)]
cases += [(2,2,start,280) for start in (3,4,5,6)]
cases += [(1,g,start,250) for g in (2,3) for start in (1,2,3,4,5,6,8)]
cases += [(k,1,start,150) for start in (1,2,4,6) for k in (1,2,3,12)]


def read_run(binary, args, file, reuse):
    if reuse and file.exists() and file.stat().st_size:
        return json.loads(file.read_text())
    data=subprocess.check_output([binary,*map(str,args)])
    result=json.loads(data)
    file.write_bytes(data)
    return result


def run(reuse=False):
    summaries = []
    for K,g,start,depth in cases:
        key = f'{K}_{g}' + (f'_s{start}' if start else '')
        t = read_run('./tree',(K,g,-1,depth,'global',start),E/f'main_{key}.json',reuse)
        e = read_run('./events',(K,g,depth,start),E/f'independent_{key}.json',reuse)
        assert not e['clipped'] and t['levels'][-1]==0
        assert t['best_T']==e['maximum'] and t['by_gap']==e['by_gap']
        assert t['count']==len(t['examples'])
        assert sum(1 if a==b else 2 for a,b in t['examples'])==e['ordered_count']
        last = -1
        jumps = {}
        for d,val in enumerate(t['by_gap']):
            if val>last:
                jumps[d]=val
                last=val
        extinction = next(i for i in range(start, depth+1) if not t['levels'][i])
        summaries.append(dict(K=K,g=g,start=start,T=t['best_T'],extinction=extinction,
                              count=t['count'],nodes=sum(t['levels']),events=e['nodes'],
                              jumps=jumps,failures=t['failures'][extinction]))
    (E/'summary.json').write_text(json.dumps(summaries,indent=2)+'\n')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--reuse',action='store_true')
    run(p.parse_args().reuse)
