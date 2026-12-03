"""Genuine disjoint ordinary target intervals. Each table is inclusion-minimal for its own interval."""
from collections import Counter
from itertools import combinations_with_replacement,product
from pathlib import Path
from random import Random
import argparse,json,sys
sys.dont_write_bytecode=True
from check_global_shear import raw,signatures

root=Path(__file__).resolve().parent
def minimize(A,q,rng):
    keep=set(A)
    cnt=Counter(x+y for x,y in combinations_with_replacement(sorted(A),2) if q<=x+y<2*q)
    assert len(cnt)==q;order=list(sorted(A));rng.shuffle(order)
    for x in order:
        rows=[x+y for y in keep if q<=x+y<2*q]
        if all(cnt[n]>=2 for n in rows):
            keep.remove(x)
            for n in rows:cnt[n]-=1
    assert min(cnt.values())>=1
    assert all(any(0<cnt[n]==1 for n in (x+y for y in keep) if q<=n<2*q) for x in keep)
    return sorted(keep)

def peak(A,B):
    rows=Counter(x+y for x in A for y in B)
    n,k=max(rows.items(),key=lambda h:h[1])
    return k,n

def run(p,limit):
    q=p*p;gs=signatures(p,limit);L=len(gs);rng=Random(384719)
    Z=(3*q-1)//2
    tables=[]
    for c in gs:
        D=raw(p,c)
        tables.append(minimize(D|{q+a for a in D},q,rng))
    opt={('R',i):v for i,v in enumerate(tables)}
    opt.update({('U',i):sorted(Z-a for a in v) for i,v in enumerate(tables)})
    choices=[[(('R',j),j)] if j==0 else [(('U',j-1),j)] if j==L
             else [(('R',j),j),(('U',j-1),j)] for j in range(L+1)]
    regions=[16*(4**j)*q for j in range(L+1)]
    intervals=[[2*h+q,2*h+2*q-1] for h in regions]
    sums=[regions[i]+regions[j] for i,j in combinations_with_replacement(range(L+1),2)]
    assert min(b-a for a,b in zip(sorted(sums),sorted(sums)[1:]))>=16*q
    # All sum ranges lie inside [center-q,center+4q], hence only self pairs can reach a designated interval.
    assert min(min(v) for v in opt.values())>=-q//2 and max(max(v) for v in opt.values())<2*q
    peaks={}
    for h,A in opt.items():
        peaks[h,h]=peak(A,A)[0]
    for i,a in enumerate(opt):
        for b in list(opt)[i+1:]:
            peaks[a,b]=peaks[b,a]=2*peak(opt[a],opt[b])[0]
    caps=[];routes=[]
    for miss in range(L+1):
        selected=[('R',i) if i<miss else ('U',i-1) for i in range(L+1) if i!=miss]
        val=max(peaks[a,b] for a,b in combinations_with_replacement(selected,2))
        caps.append(val);routes.append(selected)
    total=0;best=10**9
    for route in product(*choices):
        path=[a for a,j in route]
        peakval=max(peaks[a,b] for a,b in combinations_with_replacement(path,2))
        assert any(path[j][0]=='R' and path[j+1][0]=='U' for j in range(L))
        total+=1;best=min(best,peakval)
    result=dict(p=p,L=L,scales=L+1,phases=gs,base_tables=tables,reflect=Z,centres=regions,
                target_intervals=intervals,table_sizes=list(map(len,tables)),all_assignments=total,
                peaks_after_omitting_one=caps,proper_uniform_ordered_cap=max(caps),
                best_peak_all_requirements=best,forced_peak_by_boundary=[2*len(a) for a in tables])
    assert result['proper_uniform_ordered_cap']<best
    (root/f'concrete_checkpoints_{p}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('p,layers,table sizes,each one omitted,all assignments,min peak for full obligations',p,L+1,
          result['table_sizes'],caps,total,best)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('p',type=int);ap.add_argument('length',type=int);a=ap.parse_args()
    run(a.p,a.length)
