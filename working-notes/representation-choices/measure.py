"""Measure all records. Use --verify via verify.py for independent checks."""
import csv
import json
import math
import random

import numpy as np
from families import counts, DATA


def correlation(gaps, lag):
    if len(gaps) <= lag+1:
        return None
    a,b=gaps[:-lag],gaps[lag:]
    if np.std(a)*np.std(b) == 0:
        return None
    return float(np.corrcoef(a,b)[0,1])


def sidon_stats(points, modulus):
    def extend(taken, sums, x):
        fresh=[x+x]+[x+y for y in taken]
        if modulus:
            fresh=[y % modulus for y in fresh]
        if len(set(fresh)) < len(fresh) or any(y in sums for y in fresh):
            return None
        return fresh
    def greedy(order):
        taken,sums=[],set()
        for x in order:
            fresh=extend(taken,sums,x)
            if fresh is not None:
                taken.append(x)
                sums.update(fresh)
        return len(taken)
    lower=greedy(points)
    for seed in [17,41,83]:
        order=points.copy()
        random.Random(seed).shuffle(order)
        lower=max(lower,greedy(order))
    block=points[:18]
    best=greedy(block)
    def visit(i,taken,sums):
        nonlocal best
        if len(taken)+len(block)-i <= best:
            return
        if i == len(block):
            best=max(best,len(taken))
            return
        x=block[i]
        fresh=extend(taken,sums,x)
        if fresh is not None:
            visit(i+1,taken+[x],sums.union(fresh))
        visit(i+1,taken,sums)
    visit(0,[],set())
    available=modulus if modulus else 2*(points[-1]-points[0])+1
    upper=min(len(points),(math.isqrt(1+8*available)-1)//2)
    return dict(first18=best, lower=max(best,lower), upper=best if len(points)<=18 else upper)


def branch(a,b,n,t,cap,shared):
    """Next point on the line, within the observation horizon, checking all sums."""
    left=[x for x in a if x<=t]
    right=[x for x in b if x<=t]
    if not left or not right:
        return 0
    rep=counts(left,right,n)
    gaps=np.flatnonzero(rep[:n+1]==0)
    stop=int(gaps[0]) if len(gaps) else n
    if stop <= t or max(rep)>cap:
        return 0
    total=0
    for x in range(t+1,stop+1):
        if shared:
            ok=rep[2*x]+1<=cap and all(rep[x+y]+2<=cap for y in left)
        else:
            ok=all(rep[x+y]+1<=cap for y in right)
        total+=ok
    return int(total)


def reach_masks(a,b,n,horizon,cyclic):
    """Bit s records the existence of two representations with nonnegative increments."""
    m=n+1
    na,nb=len(a),len(b)
    aa=a+[x+m for x in a] if cyclic else a
    bb=b+[x+m for x in b] if cyclic else b
    bottom=[0]*len(bb)
    full=(1<<(horizon+1))-1
    by_sum=[0]*m
    bgaps=[bb[j+1]-bb[j] for j in range(len(bb)-1)]+[0]
    for i in range(len(aa)-1,-1,-1):
        agap=aa[i+1]-aa[i] if i+1<len(aa) else 0
        right=0
        for j in range(len(bb)-1,-1,-1):
            right=(1 | (right<<bgaps[j]) | (bottom[j]<<agap)) & full
            bottom[j]=right
            if i<na and j<nb:
                target=aa[i]+bb[j]
                if cyclic:
                    target%=m
                if target<=n:
                    by_sum[target] |= right
    return by_sum


def harmonic_profile(masks,h):
    if h==0:
        return np.zeros(len(masks))
    weights=np.r_[0.,1/np.arange(1,h+1)]
    length=(h+8)//8
    out=np.empty(len(masks))
    for start in range(0,len(masks),64):
        rows=masks[start:start+64]
        joined=b''.join(value.to_bytes(length,'little') for value in rows)
        bits=np.unpackbits(np.frombuffer(joined,np.uint8).reshape(len(rows),length),
                           axis=1,bitorder='little')[:,:h+1]
        out[start:start+len(rows)]=bits @ weights
    return out


def variation(a,b,n,cyclic):
    """Minimum total backward movement on the last half of the observation range."""
    m=n+1
    layers=[[] for _ in range(m)]
    for x in a:
        for y in b:
            t=x+y
            if cyclic:
                t%=m
            if n//2<=t<=n:
                layers[t].append(x)
    last=np.array(layers[n//2])
    dp=np.zeros(len(last),dtype=np.int64)
    for t in range(n//2+1,m):
        now=np.array(layers[t])
        change=now[:,None]-last[None,:]
        def backwards(delta):
            return np.maximum(0,np.maximum(-delta,delta-1))
        cost=backwards(change)
        if cyclic:
            cost=np.minimum(cost,np.minimum(backwards(change-m),backwards(change+m)))
        dp=(dp[None,:]+cost).min(axis=1)
        last=now
    return int(min(dp))


def difference(a,n,cyclic):
    delta=np.subtract.outer(a,a).ravel()
    if cyclic:
        return np.bincount(delta%(n+1),minlength=n+1)
    return np.bincount(delta+n,minlength=2*n+1)


def side_features(points,n,m):
    gaps=np.diff(points+([points[0]+m] if m else []))
    features={'gapmax':int(max(gaps,default=0)),'corr1':correlation(gaps,1),'corr2':correlation(gaps,2)}
    xs=np.array(points)
    for base in (2,3):
        place,values=1,[]
        while place*base<=n+1:
            freqs=np.bincount((xs//place)%base,minlength=base)/len(xs)
            values.append(float(np.max(abs(freqs-1/base))))
            place*=base
        features[f'bias{base}']=max(values,default=0)
    weights=np.exp(-xs/max(n,1))
    for q in [2,3,4,5,8]:
        features[f'root{q}']=float(abs(np.dot(weights,np.exp(2j*np.pi*xs/q)))/sum(weights))
    features.update({f'sidon_{k}':v for k,v in sidon_stats(points,m).items()})
    return features


def measure(row):
    a,b,n=row['A'],row['B'],row['N']
    cyclic=row['cyclic']
    m=n+1
    r=counts(a,b,n,cyclic)
    target=r[:m]
    assert min(target)>0
    da,db=difference(a,n,cyclic),difference(b,n,cyclic)
    energy=int(da @ db)
    assert energy==int(r @ r)
    w=max(1,math.isqrt(m))
    idx=np.arange(m) if cyclic else np.arange(-n,n+1)
    short=(np.minimum(idx,m-idx) if cyclic else abs(idx))
    indicator=(short>0)&(short<=w)
    local=int(da[indicator] @ db[indicator])
    threshold=max(2,int(np.ceil(.75*max(target))))
    # Strict on the left and weak on the right picks the left end of a plateau.
    peaks=[i for i in range(m) if (cyclic or 0<i<n) and target[i]>=threshold
           and target[i]>target[(i-1)%m] and target[i]>=target[(i+1)%m]]
    gaps=np.diff(peaks+([peaks[0]+m] if peaks and cyclic else []))
    x=np.array(a)[:,None]
    y=np.array(b)[None,:]
    ordinary=x+y
    in_window=np.ones(ordinary.shape,bool) if cyclic else (ordinary<=n)
    carry=np.bitwise_count(x).astype(int)+np.bitwise_count(y)-np.bitwise_count(ordinary)
    histogram=np.bincount(carry[in_window])
    q=max(2,math.isqrt(m))
    h=n//2
    masks=reach_masks(a,b,n,h,cyclic)
    profile=harmonic_profile(masks,h)
    bulk=profile[n//4:n//2+1]
    v=variation(a,b,n,cyclic)
    record=dict(id=row['id'],family=row['family'],N=n,A_size=len(a),B_size=len(b),
                peak=int(max(target)),global_peak=int(max(r)),min_r=int(min(target)),
                mean=float(np.mean(target)),mean2=float(np.mean(target**2)),n_peaks=len(peaks),
                peak_gap=int(max(gaps)) if len(gaps) else None,energy=energy,
                short_energy=local,short_frac=local/energy,carry_mean=float(np.mean(carry[in_window])),
                carry_zero=float(histogram[0]/sum(histogram)),wrap=float(np.mean(ordinary[in_window]>n)),
                reach0=profile[0],reach_max=float(max(profile)),reach_bulk=float(bulk.mean()),
                reach_chart=float(profile[:n//q+1].mean()),
                reach_dilated=float(profile.mean() if cyclic else profile[:n//q+1].mean()),
                variation=v,back_per_step=v/(n-n//2))
    branch_cap=int(max(counts(a,b,n))) if cyclic else int(max(r))
    for i in [1,2,3]:
        record[f'branch{i}']=branch(a,b,n,i*n//4,branch_cap,a==b)
    for tag,points in [('A',a),('B',b)]:
        if tag=='A' or a!=b:
            f=side_features(points,n,m if cyclic else 0)
        record.update({tag+'_'+k:value for k,value in f.items()})
    arrays={'r':r,'reach':profile,'carries':histogram}
    return record,arrays


if __name__=='__main__':
    rows=list(map(json.loads,(DATA/'sets.jsonl').read_text().splitlines()))
    results,arrays=[],{}
    for row in rows:
        rec,arr=measure(row)
        results.append(rec)
        arrays.update({row['id']+'__'+k:v for k,v in arr.items()})
    with (DATA/'metrics.csv').open('w',newline='') as out:
        writer=csv.DictWriter(out,fieldnames=list(results[0]))
        writer.writeheader()
        writer.writerows(results)
    np.savez_compressed(DATA/'profiles.npz',**arrays)
    print(f'{len(results)} records, {len(arrays)} arrays')
