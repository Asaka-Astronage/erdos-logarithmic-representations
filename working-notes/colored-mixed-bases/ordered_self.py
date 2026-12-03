"""Exact alternative convention: ordered self cap 3 means at most one off-diagonal unordered pair."""
import json
import subprocess
from pathlib import Path
from sat import solve,validate


def call(*args):
    return json.loads(subprocess.check_output(list(map(str,args))))


def run():
    output=[]
    for k in (1,2,3,4,12):
        dep=220
        t=call('./tree',k,1,-1,dep,'distinct')
        v=call('./events',k,1,dep,0,-1,'distinct')
        assert t['distinct'] and not v['clipped'] and not t['levels'][-1]
        assert t['by_gap']==v['by_gap'] and t['best_T']==v['maximum']
        assert sum(1+(a!=b) for a,b in t['examples'])==v['ordered_count']
        for a,b in t['examples']:
            validate(a,b,k,1,-1,t['best_T'],0,'distinct',False)
        jumps={}
        current=-1
        for d,x in enumerate(t['by_gap']):
            if x>current:
                current=x
                jumps[d]=x+2
        sat=[solve(k,1,-1,t['best_T']+j,mode='distinct',relaxed=bool(j),seconds=5) for j in (0,1)]
        assert [r['status'] for r in sat]==['SAT','UNSAT']
        output.append(dict(K=k,ordered_self=3,N=t['best_T']+2,jumps_N=jumps,
                           count=t['count'],examples=t['examples'],nodes=sum(t['levels']),sat=sat))
    Path('evidence/ordered_self.json').write_text(json.dumps(output,indent=2)+'\n')
    for x in output: print(x['K'],x['N'],x['jumps_N'],x['count'])


if __name__=='__main__':
    run()
