"""Composite-square repair search. Only the addresses with possible extraneous primitive roots need factoring."""
import json
import os
from pathlib import Path
import signal
import time
from datetime import datetime
from collections import defaultdict
from cyclotomic_repair import bad_candidates,possible_external,phi,primes,vanishes


def surviving_addresses(n,delta,b):
    top=n-2-delta
    out=defaultdict(list)
    for t in possible_external(n):
        if n%t==0 or phi(t)>n-b:continue
        s=n%t
        q=delta%t
        residues=set()
        if t%6==0 and q in (t//6,5*t//6):
            if s==1:residues.add(q)
            if s==t-1:residues.add(q+t//2-1)
        if not t%2:
            if s==2:
                if q==(t//2+1)%t:residues.add(0)
                if q==(t//2-1)%t:residues.add(1)
            if s==t-2:
                if q==(t//2+1)%t:residues.add(t//2-2)
                if q==(t//2-1)%t:residues.add(t//2-1)
        if t==6 and s==3 and q==3:residues.add(1)
        for r in {z%t for z in residues}:
            assert vanishes(n,t,r,r+delta)
            for h in range(r or t,top+1,t):
                out[h].append(t)
    if 2*delta==n and not delta%2:
        for h in range(2,top+1,2):out[h]
    return out


def timeout(_s,_f):raise TimeoutError


def wait_load(end):
    while os.getloadavg()[0]>18 and time.time()<end:time.sleep(4)
    return time.time()<end


def run(end):
    path=Path('cyclotomic_shards.jsonl')
    past={}
    if path.is_file():
        for line in path.read_text().splitlines():
            r=json.loads(line);past[tuple(r['case'])]=r
    signal.signal(signal.SIGALRM,timeout)
    sizes=[4,5,6,8,9,12,20,21,22,24,25,26,27,28,30]
    sizes+=[n for n in range(4,161) if n not in sizes and len(primes(n))!=0 and (len(primes(n))>1 or n not in primes(n))]
    for limit in (3,20,120):
        for m in sizes:
            for delta in range(m,m*m-2,m):
                key=(m,delta)
                prev=past.get(key)
                if prev and (not prev['unknown'] or prev['limit']>=limit):continue
                if not wait_load(end):return
                need=surviving_addresses(m*m,delta,m)
                fs=[]; unk=[]; tests=actual=0
                for i,(h,extra) in enumerate(sorted(need.items())):
                    if i%12==0 and not wait_load(end):return
                    signal.setitimer(signal.ITIMER_REAL,min(limit,max(.01,end-time.time())))
                    try:
                        tested,possible,failed=bad_candidates(m,m,h,h+delta,extra)
                    except TimeoutError:
                        unk.append(h);continue
                    finally: signal.setitimer(signal.ITIMER_REAL,0)
                    tests+=tested
                    actual+=possible
                    fs.extend(failed)
                rec={'case':key,'limit':limit,'all_addresses':m*m-2-delta,'tested_addresses':len(need),
                     'factor_candidates':tests,'actual_shapes':actual,'unknown':unk,'failures':fs}
                with path.open('a') as f:f.write(json.dumps(rec,separators=(',',':'))+'\n')
                past[key]=rec

if __name__=='__main__':
    import sys
    run(datetime.fromisoformat(sys.argv[1]).timestamp())
