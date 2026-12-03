"""Integer-only comparison at a common quadratic coefficient, including an irrational shift."""
import csv
import math
import os
from pathlib import Path
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS'):
    os.environ[key]='1'
import numpy as np
ROOT=Path(__file__).resolve().parent

def raw(i,model):
    if model=='0':
        return i*i//4
    if model=='1/3':
        return (3*i+1)**2//36
    # floor((i+sqrt(2))^2/4) exactly.
    return (i*i+2+math.isqrt(8*i*i))//4

def main():
    if os.getloadavg()[0]>18:
        raise SystemExit('Load average exceeds 18')
    end=(1<<22)-1
    rows=[]
    for model in ('0','1/3','sqrt(2)'):
        a=[]
        for i in range(2*math.isqrt(end)+4):
            v=max(raw(i,model),a[-1]+1 if a else 0)
            if v>end:
                break
            a.append(v)
        a=np.array(a)
        r=np.zeros(end+1,dtype=np.uint16)
        assert len(a)<np.iinfo(r.dtype).max
        for i,v in enumerate(a):
            if 2*v>end:
                break
            j=np.searchsorted(a,end-v,'right')
            r[v+a[i:j]]+=1  # unique destinations within each update
        assert int(r.sum())==int(sum(max(0,np.searchsorted(a,end-v,'right')-i)
                                      for i,v in enumerate(a)))
        for exp in (11,14,17,20,22):
            hi=(1<<exp)-1
            lo=(hi+1)//2
            rr=r[lo:hi+1]
            peak=int(rr.max());target=lo+int(rr.argmax())
            hits=[(i,j) for i,v in enumerate(a) if 2*v<=target
                  for j in [int(np.searchsorted(a,target-v))] if j<len(a) and v+a[j]==target]
            assert len(hits)==peak
            rows.append(dict(shift=model,lo=lo,hi=hi,holes=int(np.sum(rr==0)),hole_fraction=float(np.mean(rr==0)),
                             mean=float(rr.mean()),peak=peak,first_peak=target,
                             first_peak_k=' '.join(str(j-i) for i,j in hits)))
    with (ROOT/'tables/shift_comparison.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,list(rows[0]));w.writeheader();w.writerows(rows)
    for r in rows:
        if r['hi']==end:
            print(r['shift'],r['holes'],r['hole_fraction'],r['mean'],r['peak'],r['first_peak'])
if __name__=='__main__':
    main()
