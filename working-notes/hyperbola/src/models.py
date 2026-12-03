"""Mixed-stage identity, full finite comparisons, and literal d=16 edge counts."""
import os
for key in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key]='1'
import csv
import itertools
import math
import sys
from functools import cache
from pathlib import Path
import numpy as np
from analysis import TH, write, fmt
from guard import ROOT,run
reference=ROOT.parent/'20261129-1344_q_et_single_r4'
sys.path.insert(0,str(reference))
from stages import make_basis,stage,curve
tables=[]; examples=[]; stages=[]; random_law=[]; literal=[]
def counts(A,B,end):
    a=set(A); b=set(B)
    pts=sorted(a|b)
    eye=ROOT/'evidence'
    fin=eye/'pair_input.tmp'; fout=eye/'pair_output.tmp'
    fin.write_text(f'{end} {len(pts)}\n'+''.join(f'{x} {int(x in a)+2*int(x in b)}\n' for x in pts))
    assert run([str(eye/'pair_counts'),str(fin),str(fout)],900) is not None
    rows=np.fromfile(fout,dtype=np.uint32).reshape(12,end+1).astype(np.int64)
    fin.unlink(); fout.unlink()
    assert (rows[0]>=rows[1]).all()
    return rows
def measure(model,ident,rr,lo,hi,mode='total'):
    B=rr[:,lo:hi+1]
    r=B[1 if mode=='mixed' else 0]
    mx=int(r.max()); target=r==mx; threshold=int(np.quantile(r,0.99,method='higher'))
    high=r>=threshold
    for ti,th in enumerate(TH):
        s=B[2+2*ti+(1 if mode=='mixed' else 0)]
        assert np.all(s<=r)
        z=r-s
        def ratio(a,b): return fmt(float(a)/float(b)) if b else ''
        tables.append((model,ident,mode,lo,hi,th,len(r),int((r==0).sum()),int(r.sum()),int(s.sum()),mx,int(target.sum()),lo+int(np.argmax(r)),int(s[target].sum()),int(z[target].sum()),ratio(s[target].sum(),r[target].sum()),ratio(s.sum(),r.sum()),int(s.max()),int(z.max()),threshold,int(high.sum()),ratio(s[high].sum(),r[high].sum())))
        for n in (np.flatnonzero(target)[:8]+lo):
            examples.append((model,ident,mode,int(n),th,int(rr[0,n]),int(rr[1,n]),int(rr[2+2*ti,n]),int(rr[3+2*ti,n])))
def randoms():
    end=16383
    x=np.arange(1,end+1,dtype=float)
    p=np.r_[0,np.minimum(1,np.sqrt(np.log1p(x)/x))]
    for seed in range(16):
        rng=np.random.default_rng(2601129+seed)
        A=(np.flatnonzero(rng.random(end)<p[1:])+1).tolist()
        rr=counts(A,[],end)
        for lo in (512,2048,8192): measure('erdos_log',seed,rr,lo,2*lo-1)
    for lo in (512,2048,8192):
        # Exact first moments for the actual finite independent model. Diagonal
        # membership uses one Bernoulli variable. Compare with the arcsine limit.
        total=0.
        sums=[0.]*len(TH)
        for n in range(lo,2*lo):
            a=np.arange(n//2+1)
            b=n-a
            prob=p[a]*p[b]
            if n%2==0: prob[-1]=p[n//2]
            total+=prob.sum()
            for j,th in enumerate(TH): sums[j]+=prob[100*a*b<th*n*n].sum()
        for th,s in zip(TH,sums):
            alpha=(1-math.sqrt(1-4*th/100))/2
            random_law.append((lo,2*lo-1,th,fmt(total),fmt(s),fmt(s/total),fmt(4/math.pi*math.asin(math.sqrt(alpha)))))
def digits():
    for depth in (4,6,8):
        D={0}
        for j in range(depth): D|={x+4**j for x in D}
        rr=counts(D,{2*x for x in D},4**depth-1)
        assert np.all(rr[1]==1)
        for mode in ('total','mixed'): measure('digits',depth,rr,0,4**depth-1,mode)
def small_stages():
    P=set(); B=set(); psets=[]
    for p in (5,7,11):
        _,c=make_basis(p,2,0,'plain')
        psets.append(stage(p,2,1,c))
    P=psets[0]|psets[1]; B=psets[2]
    assert P.isdisjoint(B)
    end=2*max(B)
    rr=counts(P,B,end)
    for mode in ('total','mixed'): measure('L_small',0,rr,min(P)*2,end,mode)
    ref=list(csv.DictReader((reference/'stage_peaks.csv').open()))
    row=next(x for x in ref if x['case']=='review_1_0' and x['scope']=='near_union')
    n=int(row['n'])
    assert int(rr[1].max())==int(row['int_peak'])==rr[1,n]
    for th,se in enumerate(TH):
        t=2+2*th
        for lab,mask in [('all_max',rr[0]==rr[0].max()),('cross_max',rr[1]==rr[1].max())]:
            for n0 in np.flatnonzero(mask):
                stages.append(('L_small',lab,int(n0),se,int(rr[0,n0]),int(rr[1,n0]),int(rr[t,n0]),int(rr[t+1,n0])))
def height_test():
    # Same seeds, heights and admissible random affine charts as stages.py.
    d,z=1,1024
    p,q=17,67
    _,c0=make_basis(p,d,811+p); _,c=make_basis(q,d,811+q)
    P=stage(p,d,z,c0); B=stage(q,d,z,c); A=P|B; m=q*q
    d0=np.bincount(np.asarray(list(P))%m,minlength=m)
    labels=np.zeros(m,int); labels[list(c)]=1
    h=np.rint(np.fft.irfft(np.fft.rfft(d0)*np.fft.rfft(labels),n=m)).astype(int)
    assert h.sum()==len(P)*len(c)
    t=int(np.argmax(h)); peak=int(h[t])
    low=m+max(P); low+=(t-low)%m
    for symbol,n in [('lowest_common_height',low),('highest_fixed_band',(z+1)*m+t)]:
        ab=[(a,n-a) for a in A if 2*a<=n and n-a in A]
        labelled=[(a,n-a) for a in P if n-a in B]
        mixed=[(a,b) for a,b in ab if (a in P and b in B) or (a in B and b in P)]
        assert len(labelled)==peak==8110
        for th in TH:
            sm=lambda pairs:sum(100*a*b<th*n*n for a,b in pairs)
            stages.append(('L_height',symbol,n,th,len(ab),len(mixed),sm(ab),sm(mixed)))
            stages.append(('L_height_labelled',symbol,n,th,'',len(labelled),'',sm(labelled)))
def plain_member(p,d):
    graph=set(curve(p))
    @cache
    def transition(x,y,state,first):
        answer=set()
        for carry in state:
            for dx in ((0,) if first else (0,1)):
                k,z=divmod(x+dx+carry,p)
                for dy in (0,1):
                    k1,w=divmod(y+dy+k,p)
                    if (z,w) in graph: answer.add(k1)
        return tuple(sorted(answer))
    def member(label):
        state=(0,)
        for j in range(d):
            label,x=divmod(label,p); label,y=divmod(label,p)
            state=transition(x,y,state,j==0)
            if not state: return False
        return True
    return member
def literal_stage():
    # Check the compressed carry automaton against the explicit finite set.
    for p,d in [(11,2),(17,1)]:
        _,s=make_basis(p,d,0,'plain'); member=plain_member(p,d)
        assert s=={x for x in range(p**(2*d)) if member(x)}
    p,q,d,W=17,67,16,16383
    M,V=p**(2*d),q**(2*d)
    old=plain_member(p,d); now=plain_member(q,d)
    X=[x for x in range(W+1) if old(x)]
    Y=[x for x in range(W+1) if now(x)]
    v=np.zeros(W+1,dtype=int)
    y=np.array(Y)
    for x in X:
        targets=x+y[y<=W-x]
        v[targets]+=1
    mx=int(v.max()); wins=np.flatnonzero(v==mx)
    assert (M+W)*V*100<5*(M+V)**2 and (M+W)*(V+W)*100<5*(M+V)**2
    for n0 in wins:
        ys=set(Y)
        pairs=[(M+a,V+int(n0)-a) for a in X if int(n0)-a in ys]
        assert len(pairs)==mx
        for th in TH:
            assert all(100*a*b<th*(a+b)**2 for a,b in pairs)
            stages.append(('L_d16_edge','edge_cross_max',int(M+V+int(n0)),th,'',mx,'',mx))
    for i,z in enumerate(v):
        literal.append((i,int(z)))
    return dict(p=p,q=q,d=d,L=16*8**32,width=W,old_size=len(X),current_size=len(Y),M_old=M,M_new=V,peak=mx,arg_offsets=wins.tolist(),holes=int((v==0).sum()),sum_pairs=int(v.sum()))
def main():
    import json
    digits(); randoms(); small_stages(); height_test()
    report=literal_stage()
    (ROOT/'evidence/literal_stage.json').write_text(json.dumps(report,indent=2)+'\n')
    write('model_summary','model sample scope lo hi theta_percent lines holes pairs seam_pairs peak ties first_peak seam_on_peaks balanced_on_peaks seam_fraction_peaks seam_fraction_all max_seam max_balanced q99 lines_ge_q99 seam_fraction_ge_q99',tables)
    write('model_peak_lines','model sample scope n theta_percent total mixed seam mixed_seam',examples)
    write('stage_peaks','model target n theta_percent total_unordered mixed seam mixed_seam',stages)
    write('literal_stage_edge','sum_offset mixed_pairs',literal)
    write('random_expectation','lo hi theta_percent expected_pairs expected_seam finite_fraction asymptotic_fraction',random_law)
if __name__=='__main__': main()
