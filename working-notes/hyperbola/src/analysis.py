"""Emit figure-ready CSV. Frequencies for 'optimal' count each A once at fixed N."""
import csv
import hashlib
import itertools
import json
import math
from bisect import bisect_right
from collections import Counter
from pathlib import Path
from statistics import fmean
from guard import ROOT
F=ROOT/'figures'
TH=(5,10,15,20,24)
def write(name,header,rows):
    with (F/(name+'.csv')).open('w',newline='') as f:
        wr=csv.writer(f)
        wr.writerow(header.split())
        wr.writerows(rows)
def fmt(x):
    return '' if x is None else f'{x:.10g}'
def series(A,N):
    rows=[[] for _ in range(N+1)]
    for i,a in enumerate(A):
        for b in A[i:]:
            if a+b>N: break
            rows[a+b].append((a,b))
    return rows
def aslist(values):
    return ' '.join(map(str,values))
def var(v):
    m=fmean(v)
    return fmean((x-m)**2 for x in v)
def cov(x,y):
    a,b=fmean(x),fmean(y)
    return fmean((i-a)*(j-b) for i,j in zip(x,y))
def prefix(v):
    return list(itertools.accumulate(v,initial=0))
def choice(N,sets):
    def order(A):
        return hashlib.sha256((str(N)+' '+aslist(A)).encode()).digest()
    return min(range(len(sets)),key=lambda i:order(sets[i]))
def nested(start,look,start_n=55):
    A=start.copy()
    opts={start_n:tuple(start)}
    for n in range(start_n+1,201):
        old=set(A)
        def score(k,points):
            if k==n+look:
                return ((),0,())
            w=sum(k-a in points for a in points if a*2<=k)
            best=None
            for add in (0,1):
                if not w+add: continue
                tail,num,bits=score(k+1,points|{k} if add else points)
                key=(tuple(sorted((w+add,)+tail,reverse=True)),num+add,(add,)+bits)
                if best is None or key<best: best=key
            return best
        if look==1: add=not any(n-a in old for a in A if 2*a<=n)
        else: add=score(n,old)[2][0]
        if add: A.append(n)
        opts[n]=tuple(A)
    return opts
def ceil_set(N,x): return tuple(a for a in x if a<=N)

def main():
    raw=[json.loads(s) for s in (ROOT/'evidence/optima.jsonl').read_text().splitlines()]
    assert [s['N'] for s in raw]==list(range(56,201))
    hand=json.loads((ROOT.parent.parent/'RESULTS/et_hand_grid/data.json').read_text())
    fixture=json.loads((ROOT.parent/'20261129-1126_et_windows/fixtures.json').read_text())['prefix6']['A']
    sat_rows=[json.loads(s) for s in (ROOT/'evidence/kissat.jsonl').read_text().splitlines()]
    controls={tuple(fixture)}
    for rec in sat_rows:
        if rec['N']==200 and rec['status']=='SAT' and rec['budget'] is None: controls.add(tuple(rec['A']))
    paths={f'greedy{h}':nested(hand['55']['A'],h) for h in (1,8)}
    seed56=raw[0]['sets'][choice(56,raw[0]['sets'])]
    for h in (1,8): paths[f'from56_greedy{h}']=nested(seed56,h,56)
    goal=raw[-1]['sets'][0]
    paths['terminal_prefix']={n:ceil_set(n,goal) for n in range(56,201)}
    geom,products,gaps,residues,offsets,absolute=(Counter() for _ in range(6))
    solutions,peaks,locations,frontier,move,wins,sequences=[],[],[],[],[],[],[]
    prev=None
    for rec in raw:
        N,t=rec['N'],rec['t']
        opts=list(map(tuple,rec['sets']))
        pick=choice(N,opts)
        sample=[('optimal',i,A) for i,A in enumerate(opts)]
        sample.extend((g,0,p[N]) for g,p in paths.items())
        sample.extend(('minimax_control',i,A) for i,A in enumerate(sorted({ceil_set(N,A) for A in controls})))
        if str(N) in hand: sample.append(('hand_grid',0,tuple(hand[str(N)]['A'])))
        occ=Counter()
        patterns=set()
        reds_chosen=set()
        for group,i,A in sample:
            rows=series(A,N)
            rr=[len(v) for v in rows]
            reds=[n for n,r in enumerate(rr) if r==3]
            fours=[n for n,r in enumerate(rr) if r==4]
            if group=='optimal':
                assert min(rr)==1 and max(rr)==3 and len(reds)==t
                occ.update(reds); patterns.add(tuple(reds))
                if i==pick: reds_chosen=set(reds)
            r1=[int(r==1) for r in rr]; r3=[int(r==3) for r in rr]
            diag={2*a for a in A}
            rr_o=[2*r-int(n in diag) for n,r in enumerate(rr)]
            P=prefix(rr); Po=prefix(rr_o)
            def drift(P):
                D=[r-(n+1)*P[-1]/(N+1) for n,r in enumerate(P[1:])]
                return D,max(map(abs,D)),math.sqrt(fmean(v*v for v in D))
            D,amp,rms=drift(P); Do,ampo,rmso=drift(Po)
            solutions.append((N,group,i,int(group=='optimal' and i==pick),len(A),aslist(A),min(rr),max(rr),len(reds),len(fours),aslist(reds),aslist(fours),P[-1],fmt(amp),fmt(rms),Po[-1],fmt(ampo),fmt(rmso)))
            for n in range(1,N+1):
                r=rr[n]; pairs=rows[n]; label=r
                for th in TH:
                    seam=sum(100*a*b<th*n*n for a,b in pairs)
                    geom[group,N,label,th,seam]+=1
                for a,b in pairs:
                    j=min(9,40*a*b//(n*n)) if a else -1
                    products[group,N,label,j]+=1
                    if r in (3,4): peaks.append((N,group,i,n,r,a,b,a*b,n*n,fmt(a*b/(n*n)),fmt(a/b)))
                if group=='optimal' or (group in paths and i==0):
                    for k in (0,4,16,64,256,1024,4096):
                        absolute[group,N,k,n//32,'all']+=r
                        absolute[group,N,k,n//32,'le_k']+=sum(a*b<=k for a,b in pairs)
                for m in (2,4,8): residues[group,N,m,n%m,'total']+=1; residues[group,N,m,n%m,'red']+=r==3
                if group=='optimal' and i==pick or group in paths:
                    sequences.append((N,group,i,n,r,rr_o[n],int(r==3),P[n+1],fmt(D[n]),Po[n+1],fmt(Do[n])))
            for d in (b-a for a,b in zip(reds,reds[1:])): gaps[group,N,d]+=1
            for n in range(1,N+1):
                b=bisect_right(A,n)
                red=rr[n]==3
                delta=n-A[b-1]
                offsets[group,N,'nearest_left',delta,'all']+=1
                if red: offsets[group,N,'nearest_left',delta,'red']+=1
                for x in A[:b]:
                    offsets[group,N,'all_left',n-x,'all']+=1
                    if red: offsets[group,N,'all_left',n-x,'red']+=1
            m=(N+1)//3
            for L in sorted({m,*(1<<j for j in range(m.bit_length()))}):
                def windows(p): return [p[s+L]-p[s] for s in range(m,2*m+1)]
                W1,W3=windows(prefix(r1)),windows(prefix(r3))
                v1,v3,c13=var(W1),var(W3),cov(W1,W3)
                for conv,Q in [('unordered',P),('ordered',Po)]:
                    W=windows(Q); mu=fmean(W); V=var(W)
                    if conv=='unordered' and max(rr)<=3:
                        assert abs(V-(v3+v1-2*c13))<1e-8
                    corr=cov(W,W3)/math.sqrt(V*v3) if V*v3 else None
                    wins.append((N,group,i,conv,m,L,m+1,fmt(mu),fmt(V),fmt(V/mu),fmt(V/L),fmt(v3),fmt(v1),fmt(c13),fmt(corr)))
        for n in range(N+1): locations.append((N,n,occ[n],len(opts),fmt(occ[n]/len(opts))))
        possible={n for n,c in occ.items() if c}
        forced={n for n,c in occ.items() if c==len(opts)}
        frontier.append((N,3,t,fmt(t/(N+1)),len(opts),len(patterns),len(possible),aslist(sorted(possible)),len(forced),aslist(sorted(forced)),pick))
        if prev:
            n0,old,oldocc,oldred,chains=prev
            common=sum(occ[n]*oldocc[n] for n in range(N))/(len(old)*len(opts))
            prior=set(old)
            alive={A:1+chains.get(ceil_set(N-1,A),0) for A in opts}
            edges=sum(ceil_set(N-1,A) in prior for A in opts)
            proj=ceil_set(N-1,opts[pick])
            move.append((N-1,N,len(old),len(opts),edges,len({ceil_set(N-1,A) for A in opts}&prior),max(alive.values()),int(proj==old[choice(N-1,old)]),aslist(sorted(oldred-reds_chosen)),aslist(sorted(reds_chosen-oldred)),fmt(common),fmt(len(oldred)-common),fmt(t-common)))
        else: alive={A:1 for A in opts}
        prev=N,opts,occ,reds_chosen,alive
    write('frontier','N min_max min_red density_0_to_N n_solutions n_patterns n_possible possible_red n_forced forced_red representative_id',frontier)
    write('solutions','N family id representative size A min_r max_r n_red n_four red_n four_n total_r max_abs_D rms_D total_ordered max_abs_D_ordered rms_D_ordered',solutions)
    write('peak_points','N family id n r a b ab n_squared ab_over_n2 a_over_b',peaks)
    write('red_locations','N n optimal_sets_red optimal_sets fraction',locations)
    write('movement','N0 N1 old_sets next_sets prefix_edges extendable_old longest_optimal_run_ending_here chosen_prefix_equal chosen_lost chosen_gained expected_intersection expected_lost expected_gained',move)
    write('seam_counts','family N r theta_percent n_seam n_lines',((*key,value) for key,value in sorted(geom.items())))
    write('product_bins','family N r bin n_pairs',((*key,value) for key,value in sorted(products.items())))
    write('red_gaps','family N gap count',((*key,value) for key,value in sorted(gaps.items())))
    write('red_residues','family N modulus residue eligible red',((*key[:-1],v,residues[key[:-1]+('red',)]) for key,v in sorted(residues.items()) if key[-1]=='total'))
    write('element_offsets','family N kind difference eligible red',((*key[:-1],v,offsets[key[:-1]+('red',)]) for key,v in sorted(offsets.items()) if key[-1]=='all'))
    write('absolute_hyperbola','family N k floor_n_over_32 all_pairs ab_le_k',((*key[:-1],v,absolute[key[:-1]+('le_k',)]) for key,v in sorted(absolute.items()) if key[-1]=='all'))
    write('windows','N family id convention base L starts mean variance F V_over_L var_red var_one cov_one_red corr_count_red',wins)
    write('cumulative','N family id n r r_ordered red R D R_ordered D_ordered',sequences)
if __name__=='__main__': main()
