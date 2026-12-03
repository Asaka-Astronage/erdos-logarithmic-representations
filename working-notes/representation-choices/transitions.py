"""Exact adjacent jumps and separate small/large gap contributions at the sampled scale."""
import bisect
import csv
import json
import math
import numpy as np
from families import DATA
from measure import harmonic_profile, reach_masks
from verify import pairs_by_sum


def dist(source,target,h,m):
    values=source
    if m:
        values=[x-m for x in source]+source+[x+m for x in source]
    best=math.inf
    for c in target:
        i=bisect.bisect_right(values,c)
        if i>0:
            best=min(best,max(0,c-h-values[i-1]))
        if i<len(values):
            best=min(best,values[i]-c)
        if best==0:
            break
    return int(best)


def main():
    rows=list(map(json.loads,(DATA/'sets.jsonl').read_text().splitlines()))
    profiles=np.load(DATA/'profiles.npz')
    potentials=[]
    jumps=[]
    mismatch=[]
    for row in rows:
        a,b,n,cyclic=row['A'],row['B'],row['N'],row['cyclic']
        m=n+1 if cyclic else 0
        for side,points in [('A',a),('B',b)]:
            xs=np.array(points)
            def potential(t):
                dist=xs-t
                if cyclic:
                    dist%=m
                return float((1/np.sqrt(dist[dist>0])).sum())
            roots=[potential(t) for t in points]
            potentials.append(dict(id=row['id'],side=side,at_zero=potential(0),at_min=roots[0],
                                   at_points_mean=float(np.mean(roots)),at_points_max=max(roots)))
        layers=pairs_by_sum(a,b,n,cyclic)
        values=[dist(layers[t],layers[t+1],1,m) for t in range(n//2,n)]
        worst=max(values)
        t=n//2+values.index(worst)
        jumps.append(dict(id=row['id'],n=t,back=worst,mean_independent=sum(values)/len(values),
                          first_n=layers[t],first_next=layers[t+1]))
        h=n//2
        width=n//max(2,math.isqrt(n+1))
        short=harmonic_profile(reach_masks(a,b,n,width,cyclic),width)
        all_h=profiles[row['id']+'__reach']
        lo=slice(None) if cyclic else slice(0,width+1)
        mean0=float(short[lo].mean())
        hs=math.fsum(1/k for k in range(width+1,h+1))
        miss=hs-float((all_h[lo]-short[lo]).mean())
        assert miss>=-1e-11
        mismatch.append(dict(id=row['id'],N=n,B=width,H=h,short_success=mean0,
                             long_miss=max(0.,miss),total=mean0+max(0.,miss)))
    with (DATA/'potentials.csv').open('w',newline='') as out:
        writer=csv.DictWriter(out,fieldnames=list(potentials[0]))
        writer.writeheader()
        writer.writerows(potentials)
    (DATA/'jumps.jsonl').write_text(''.join(json.dumps(x)+'\n' for x in jumps))
    with (DATA/'mismatch.csv').open('w',newline='') as out:
        writer=csv.DictWriter(out,fieldnames=list(mismatch[0]))
        writer.writeheader()
        writer.writerows(mismatch)
    print(f'{len(jumps)} exact adjacent maxima and short/long decompositions')


if __name__=='__main__':
    main()
