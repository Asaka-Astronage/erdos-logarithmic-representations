"""Tighten whole-set Sidon bounds using local single-threaded kissat via stdin."""
from collections import defaultdict
import csv
import itertools
import json
import math
import subprocess

from families import DATA


def conflicts(points,m):
    buckets=defaultdict(list)
    for j,b in enumerate(points):
        for i in range(j+1):
            s=points[i]+b
            buckets[s % m if m else s].append((i+1,j+1))
    return {tuple(-i for i in sorted(set(pair+other))) for group in buckets.values()
            for pair,other in itertools.combinations(group,2)}


def ask(points,m,k,bad):
    n=len(points)
    clauses=sorted(bad)
    # A true gate (i,j) certifies at least j selected among positions 1,...,i.
    gates={}
    variable=n
    for i in range(1,n+1):
        for j in range(1,min(i,k)+1):
            variable+=1
            gates[i,j]=variable
            prev=([gates[i-1,j]] if (i-1,j) in gates else [])
            clauses.append([-variable]+prev+[i])
            if j>1:
                clauses.append([-variable]+prev+[gates[i-1,j-1]])
    clauses.append([gates[n,k]])
    cnf=f'p cnf {variable} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)
    run=subprocess.run(['kissat','-q','--seed=1','--conflicts=6000'],input=cnf,
                       capture_output=True,text=True,check=False)
    if run.returncode==20:
        return 'UNSAT',[]
    if run.returncode==0 and 'UNKNOWN' in run.stdout:
        return 'UNKNOWN',[]
    if run.returncode!=10:
        raise RuntimeError((run.returncode,run.stdout[-500:],run.stderr))
    model={int(w) for line in run.stdout.splitlines() if line.startswith('v ')
           for w in line[2:].split() if int(w)>0}
    chosen=[x for i,x in enumerate(points,1) if i in model]
    sums=[(a+b)%m if m else a+b for j,a in enumerate(chosen) for b in chosen[j:]]
    assert len(chosen)>=k and len(set(sums))==len(sums)
    return 'SAT',chosen


def main():
    rows=list(map(json.loads,(DATA/'sets.jsonl').read_text().splitlines()))
    with (DATA/'metrics.csv').open() as f:
        metrics={r['id']:r for r in csv.DictReader(f)}
    cache={}
    output=[]
    for row in rows:
        for side in ['A','B']:
            points=row[side]
            m=(row['N']+1 if row['cyclic'] else 0)
            key=(tuple(points),m)
            if key not in cache:
                met=metrics[row['id']]
                lower=int(met[side+'_sidon_lower'])
                width=points[-1]-points[0]
                upper=min(int(met[side+'_sidon_upper']),
                          (1+math.isqrt(1+(4*(m-1) if m else 8*width)))//2)
                calls=[]
                witness=None
                if len(points)<=80 and lower<upper:
                    bad=conflicts(points,m)
                    tried=set()
                    while lower<upper:
                        options=[k for k in range(lower+1,upper+1) if k not in tried]
                        if not options or len(calls)>=8:
                            break
                        k=min(options,key=lambda v:abs(v-(lower+upper+1)/2))
                        tried.add(k)
                        status,chosen=ask(points,m,k,bad)
                        calls.append([k,status])
                        if status=='UNSAT':
                            upper=k-1
                        if status=='SAT':
                            lower=len(chosen)
                            witness=chosen
                assert lower<=upper
                cache[key]=dict(lower=lower,upper=upper,queries=calls,witness=witness)
            output.append(dict(id=row['id'],side=side,**cache[key]))
    (DATA/'sidon.jsonl').write_text(''.join(json.dumps(r)+'\n' for r in output))
    print(sum(r['lower']==r['upper'] for r in output),'of',len(output),'exact side instances')


if __name__=='__main__':
    main()
