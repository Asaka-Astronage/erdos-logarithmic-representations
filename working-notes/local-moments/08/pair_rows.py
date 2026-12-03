"""Generate a quadratic zero-event proof for unrestricted pairs of integer targets."""
from itertools import combinations
from pathlib import Path
import json
import numpy as np

def discover(K,M,N):
    board=np.arange(1<<N,dtype=np.int32)
    good={}
    for n in range(1,N+1):
        a=board[:1<<n]
        r=2*(a>>(n-1)&1)
        for i in range(1,n//2+1):
            r+=(2-int(i*2==n))*(a>>(i-1)&1)*(a>>(n-i-1)&1)
        good[n]=(r<=K) & ((r>0) | (n<M))
    rows={(s,n):board[:1<<n][good[n] & np.tile(good[s],1<<(n-s))]
          for n in range(2,N+1) for s in range(1,n)}
    seen=set()
    steps=[]
    changed=True
    while changed:
        changed=False
        for row, atoms in rows.items():
            n=row[1]
            if not len(atoms):
                return dict(K=K,M=M,N=N,steps=steps,empty=row)
            for d in (1,2):
                for sites in combinations(range(n),d):
                    m=sum(1<<i for i in sites)
                    for val in range(1<<d):
                        value=sum(1<<i for j,i in enumerate(sites) if val>>j&1)
                        if (m,value) in seen or np.any((atoms&m)==value):
                            continue
                        seen.add((m,value))
                        steps.append([row,m,value])
                        changed=True
                        for key,old in rows.items():
                            if m<1<<key[1]:
                                rows[key]=old[(old&m)!=value]
    print('stationary',K,M,N,len(seen),sum(map(len,rows.values())),flush=True)
    return None

if __name__=='__main__':
    import sys
    k,m,n=map(int,sys.argv[1:])
    proof=discover(k,m,n)
    if proof:
        print(len(proof['steps']),'steps; contradiction at',proof['empty'])
        Path(f'pair_{k}_{m}_{n}.json').write_text(json.dumps(proof)+'\n')
