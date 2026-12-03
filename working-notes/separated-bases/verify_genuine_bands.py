"""Read the stored rational certificates. Reconstruct mixed fibers by target complements."""
import json,math
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

base=Path(__file__).resolve().parent
src=base.parent/'20261130-0256_et_exc_r2'/'finite_extension'
pfx=list(map(int,(src/'final.txt').read_text().split()))
prior=json.loads((src/'final_check.json').read_text())
assert prior['all_peak']==38 and prior['holes']==0 and prior['full_prefix']==pfx[0]
assert len(pfx)-2==pfx[1]==prior['size']


def cap(x):
    v=math.isqrt(math.isqrt(10**24//x))
    assert x*v**4<=10**24<x*(v+1)**4
    return v


def run(path):
    cert=json.loads(path.read_text());data=cert['info']
    t0=F(*data['T0']);t1=t0**4;l=math.ceil(t1);u=math.ceil(t1**4)-1
    assert [[math.ceil(t0),l-1],[l,u]]==data['target_ranges']
    # 1.1 < log(T0) < 1.2, verified by the series log z = 2 atanh((z-1)/(z+1)).
    y=(t0-1)/(t0+1)
    low=2*sum(y**(2*j+1)/F(2*j+1) for j in range(12))
    high=low+2*y**25/(25*(1-y*y))
    assert F(11,10)<low<high<F(6,5)
    for k,t in enumerate(data['thresholds']):
        assert (t-2)**4 < 12**4*(1+(4**k)*low)<12**4*(1+(4**k)*high)<(t-1)**4
    shift=math.isqrt(l-1)+1
    ss=[x+shift for x in pfx[2:] if x+shift<=u];small=set(ss[:bisect_right(ss,l*l)])
    p=range(math.isqrt(math.ceil(t0)-1)+1,l)
    assert data['vertices']==[len(p),len(ss)]
    assert u-2*shift<=pfx[0] and l-2*shift>=0 and pfx[2]==0
    for stage,pts in enumerate((list(p),ss)):
        win=max(bisect_right(pts,a+math.isqrt(a))-k for k,a in enumerate(pts))
        assert win==data['windows'][stage] and win<=12
    dead=set(data['removed_old']);ct=0
    for kind,flows,t,certq in zip(('old','mix'),(cert['old_flows'],cert['mixed_flows']),
                                  data['thresholds'],data['packing_intervals']):
        row={};raw=live=0;old_active=set()
        for n in range(1,2*l if kind=='old' else l*l):
            if kind=='old':
                pairs=[((0,a),(0,n-a)) for a in p if a<=n-a and n-a in p]
            else:
                pairs=[((0,a),(1,n-a)) for a in p if n-a in small and min(a,n-a)**2>n]
            raw=max(raw,len(pairs))
            live=max(live,sum(all(i or x not in dead for i,x in e) for e in pairs))
            if len(pairs)>=t:
                row[n]=pairs
                old_active.update(x for e in pairs for i,x in e if i==0)
        assert raw==data['raw_peaks_old_self_balanced_mixed_current_self_upper'][0 if kind=='old' else 1]
        assert live==data['live_peaks_old_balanced_mixed'][0 if kind=='old' else 1] and live<t
        total=0;used=Counter()
        for n,z,out in flows:
            out=set(map(tuple,out))
            edges=[tuple(dict.fromkeys(e)) for e in row[n] if all(v in out for v in e)]
            assert len(edges)>=t
            # The listed support is exactly one permitted witness; no unaccounted endpoint.
            assert set(v for e in edges for v in e)==out and len(edges)==t
            used.update({v:z for v in out});total+=z;ct+=1
        assert all(n<=cap(v[1]) for v,n in used.items())
        lower=F(total,10**6);upper=F(sum(cap(x)+1 for x in old_active),10**6*t)
        assert lower==F(*certq[:2]) and upper==F(*certq[2:]) and lower<=upper<=12
    survivors=set(p)-dead
    assert all(any(n-b in survivors for b in survivors) for n in range(math.ceil(t0),l))
    print(path.name,'both whole intervals, shared constants, flows, deletions checked',ct,len(dead),flush=True)


if __name__=='__main__':
    for p in sorted(base.glob('genuine_*.json')):
        run(p)
