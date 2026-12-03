"""Replay semantic checks on the stored outputs without rerunning long searches."""
from collections import Counter
from itertools import combinations_with_replacement
import json
from pathlib import Path
from sat import validate
from sweep import cases, run
from shapes import classify, run as shapes


E=Path('evidence')


def rows(name):
    return [json.loads(line) for line in (E/name).read_text().splitlines() if line.strip()]

def table_rows(prefix):
    lines=Path('EXPERIMENT.md').read_text().splitlines()
    i=next(i for i,line in enumerate(lines) if line.startswith(prefix))+2
    result=[]
    while i<len(lines) and lines[i].startswith('|'):
        result.append([x.strip() for x in lines[i].strip('|').split('|')])
        i+=1
    return result


def verify():
    run(reuse=True)
    shapes()
    for k,g,s,depth in cases:
        suffix=f'_s{s}' if s else ''
        t=json.loads((E/f'main_{k}_{g}{suffix}.json').read_text())
        assert (t['K'],t['g'],t['start'],t['depth'],t['d'],t['global'])==(k,g,s,depth,-1,True)
        for a,b in t['examples']:
            validate(a,b,k,g,-1,t['best_T'],s,'global',False)
    sat_rows=rows('sat.jsonl')
    for r in sat_rows:
        if r['status']=='SAT':
            validate(r['A'],r['B'],*(r[c] for c in ('K','g','d','T','start','mode','relaxed')))
    low=json.loads((E/'standalone_2_2_lower.json').read_text())
    hi=json.loads((E/'standalone_2_2_upper.json').read_text())
    assert (low['status'],hi['status'],low['seconds'],hi['seconds'])==('SAT','UNKNOWN',900,900)
    validate(low['A'],low['B'],2,2,-1,122,0,'global',False)
    witnesses=json.loads((E/'main_2_2.json').read_text())['examples']
    assert [low['A'],low['B']] in witnesses or [low['B'],low['A']] in witnesses
    fixed=rows('boundary_sat.jsonl')+rows('boundary_extra.jsonl')
    tradeoff=rows('tradeoff.jsonl')
    boundaries=fixed+tradeoff
    for r in boundaries:
        k,g,d,z=r['K'],r['g'],r['d'],r['last_T']
        assert r['upper']=='UNSAT' and r['lower']=='SAT'
        validate(r['A'],r['B'],k,g,d,z,0,'global',False)
        for a,b in r['parents']:
            validate(a,b,k,g,r['upper_d'],z,0,'global',True)
    for d in (1,2):
        t=json.loads((E/f'rank_3_2_{d}.json').read_text())
        v=json.loads((E/f'checkrank_3_2_{d}.json').read_text())
        w=json.loads((E/f'pairrank_3_2_{d}.json').read_text())
        assert t['best_T']==v['maximum']==w['best_T']
        assert not(v['clipped'] or w['stopped'] or w['clipped'] or t['levels'][-1])
        assert t['count']==w['count']==1 and v['ordered_count']==2
        assert t['examples']==[[w['A'],w['B']]]
    rank3=json.loads((E/'pairrank_3_2_3.json').read_text())
    assert not rank3['stopped'] and not rank3['clipped']
    validate(rank3['A'],rank3['B'],3,2,3,rank3['best_T'],0,'global',False)
    lower=json.loads((E/'lower_3_2_3.json').read_text())
    assert lower['status']=='SAT' and (lower['T'],lower['A'],lower['B'])==(rank3['best_T'],rank3['A'],rank3['B'])
    parts=[E/f'upper_3_2_3_{p}.json' for p in (0,1)]
    upper=[json.loads(file.read_text()) for file in parts]
    for i,v in enumerate(upper):
        assert (v['K'],v['g'],v['d'],v['T'],v['part'],v['parts'],v['status'])==(3,2,3,rank3['best_T']+1,i,2,'UNSAT')
    assert sum(v['entered'] for v in upper)==upper[0]['prefixes_seen']==upper[1]['prefixes_seen']
    extra_status='verified'
    # Removed hypotheses in the written discussion are checked with exact integer counts.
    def caps(a,b):
        return (Counter(x+y for x in a for y in b),
                Counter(x+y for x,y in combinations_with_replacement(a,2)),
                Counter(x+y for x,y in combinations_with_replacement(b,2)))
    c,a,b=caps([0,1,4],[0,2,5])
    assert all(c[n]==1 for n in range(6)) and c[6]==2 and max(a.values())==max(b.values())==1
    c,a,b=caps([0,1,4,5,16,17,20],[0,2,8,10])
    assert all(c[n] for n in range(21)) and max(c.values())==1
    assert min(n for n in a if a[n]>2)==21 and max(b.values())<=2
    c,a,b=caps([0,1,4,100],[0,2])
    assert all(c[n]==1 for n in range(5)) and not c[5] and max(c.values())==max(a.values())==max(b.values())==1
    stress=rows('adversarial.jsonl')
    assert all(r['exceeds_four_d']==0 for r in stress)
    assert all(r['longest']==5*r['g']*r['h'] for r in stress if r['complete'])
    for row in tradeoff:
        d=row['d']
        pair=json.loads((E/f'pairrank_2_3_{d}.json').read_text())
        dense=json.loads((E/f'rank_2_3_{d}.json').read_text())
        events=json.loads((E/f'checkrank_2_3_{d}.json').read_text())
        assert not any((pair['stopped'],pair['clipped'],dense['levels'][-1],events['clipped']))
        assert row['last_T']==pair['best_T']==dense['best_T']==events['maximum']
        assert pair['count']==dense['count'] and sum(1+(a!=b) for a,b in dense['examples'])==events['ordered_count']
    assert [r['d'] for r in tradeoff]==list(range(10))
    f9=json.loads((E/'frontier_2_3_9.json').read_text())
    assert tuple(f9[k] for k in ('K','g','d','depth','global'))==(2,3,9,179,True)
    assert f9['levels'][-1]==len(f9['frontier'])==14
    assert f9['frontier']==tradeoff[-1]['parents']
    ordered=json.loads((E/'ordered_self.json').read_text())
    assert [(r['K'],r['N']) for r in ordered]==[(1,11),(2,30),(3,40),(4,42),(12,43)]
    for row in ordered:
        assert [r['status'] for r in row['sat']]==['SAT','UNSAT']
        for a,b in row['examples']:
            validate(a,b,row['K'],1,-1,row['N']-2,0,'distinct',False)
            for side in (a,b):
                assert max(Counter(x+y for x in side for y in side).values())<=3
    # Directly enumerated extrema vs the external table of ordered full low tiles (§5).
    known_counts=[2,2,6,2,14,2,20,6,14,2,84,2,14,14,70]
    small_equal=[r for r in rows('shape_audit.jsonl') if 2<=r['g']==r['h']<=16]
    assert [r['oriented_extrema'] for r in small_equal]==[2*n for n in known_counts]
    projection=json.loads((E/'projection.json').read_text())
    assert projection['instances']==1488 and projection['assignments']==476832
    summaries={(r['K'],r['g'],r['start']):r for r in json.loads((E/'summary.json').read_text())}
    for k,g,n,count in table_rows('| K | g | 順位無制約の最大 N'):
        row=summaries[int(k),int(g),0]
        assert (int(n),int(count))==(row['T']+2,row['count'])
    for label,*values in table_rows('| (K,g) | 交差だけで初棄却 t |'):
        k,g=map(int,label.strip('()').split(','))
        log=json.loads((E/f'main_{k}_{g}.json').read_text())
        flags=[{int(f) for f,n in level.items() if n} for level in log['failures']]
        first=lambda mask:next(i for i,level in enumerate(flags) if any(mask(f) for f in level))
        assert list(map(int,values))==[first(lambda f:f==2),first(lambda f:f in (4,8,12)),
            first(lambda f:f&2 and f&12),next(i for i,n in enumerate(log['levels']) if not n)]
    for start,*cells in table_rows('| N₀ | K=1,g=2 |'):
        for (k,g),value in zip(((1,2),(1,3),(2,2)),cells):
            if value:
                assert int(value)==summaries[k,g,int(start)-2]['T']+2
    d0=next(r for r in json.loads((E/'calibration.json').read_text()) if r['K']==3 and r['mode']=='global')
    for d,v22,v23,v32 in table_rows('| d | K=2,g=2 |'):
        d=int(d)
        jumps=summaries[2,2,0]['jumps']
        assert int(v22)==2+max(v for x,v in jumps.items() if int(x)<=d)
        assert int(v23)==2+next(r['last_T'] for r in tradeoff if r['d']==d)
        if v32:
            t=d0['last_T'] if d==0 else json.loads((E/f'pairrank_3_2_{d}.json').read_text())['best_T']
            assert int(v32)==t+2
    from cap_profile import self_peak
    caps_free=rows('cap_profile.jsonl')
    assert len(caps_free)==7
    for table,row in zip(table_rows('| K | d | 自動的な上限 g₀ |'),caps_free,strict=True):
        k,d,g,N,required=map(int,table)
        assert (k,d,g,N,required)==tuple(row[x] for x in ('K','d','redundant_g','N','minimum_g'))
        assert g==(k*(2*d+1)+1)//2
        dense=json.loads((E/f'rank_{k}_{g}_{d}.json').read_text())
        pair=json.loads((E/f'pairrank_{k}_{g}_{d}.json').read_text())
        assert not any((dense['levels'][-1],pair['clipped'],pair['stopped']))
        assert dense['best_T']==pair['best_T']==N-2
        assert dense['count']==pair['count']==len(dense['examples'])==row['count']
        assert min(max(self_peak(a),self_peak(b)) for a,b in dense['examples'])==required
        w=row['witness']
        assert w['status']=='SAT'
        validate(w['A'],w['B'],k,required,d,N-2,0,'global',False)
    audited=rows('shifts_audit.jsonl')
    assert [v['width'] for v in audited]==[8,10,12,13,14,15,16,17]
    for v in audited:
        w=v['width']
        assert v['pairs_up_to_swap']==2**w*(2**w+1)//2
        assert v['fixed_displacement_fibers']==(2*w-1)*sum(v['cross_exact_0_to_3'])
    iso_end=[]
    for ks,gs,rs,ns,numbers in table_rows('| K | g | H | 達成した N'):
        k,g,r,n=map(int,(ks,gs,rs,ns))
        w=json.loads((E/f'isolated_{k}_{g}_{r}.json').read_text())
        assert (w['K'],w['g'],w['radius'],w['N'])==(k,g,r,n)
        a,b=w['A'],w['B']
        T=n-2
        validate(a,b,k,g,-1,T,0,'global',False)
        c=Counter(x+y for x in a for y in b)
        end=classify(a,b,T+1,k,g,0)
        assert end[0]['miss'] and all(r['cross'] for r in end[1:])
        iso_end.append(dict(K=k,g=g,radius=r,T=T,choices=end))
        for side,other,label,expected in zip((a,b),(b,a),('A','B'),map(int,numbers.split(',')),strict=True):
            pts=[x for x in side if x>=max(1,T//8) and all(x==y or abs(x-y)>r for y in side)]
            assert pts==w[f'isolated_{label}'] and len(pts)==expected>=2
            assert all(any(T//2<=x+y<=T and c[x+y]==1 for y in other) for x in pts)
    (E/'isolated_frontiers.json').write_text(json.dumps(iso_end,indent=2)+'\n')
    dense4=json.loads((E/'rank_4_2_1.json').read_text())
    pair4=json.loads((E/'pairrank_4_2_1.json').read_text())
    sat4=json.loads((E/'lower_4_2_1.json').read_text())
    assert not any((dense4['levels'][-1],pair4['clipped'],pair4['stopped']))
    assert dense4['best_T']==pair4['best_T']==sat4['T']==206
    assert dense4['count']==pair4['count']==1 and dense4['examples']==[[sat4['A'],sat4['B']]]
    assert [pair4['A'],pair4['B']]==dense4['examples'][0] and sat4['status']=='SAT'
    a,b=pair4['A'],pair4['B']
    validate(a,b,4,2,1,206,0,'global',False)
    c,ca,cb=caps(a,b)
    neg=[x for x,y in zip(a,b) if y==x-1]
    repeated=Counter(x+y for i,x in enumerate(neg) for y in neg[i+1:])
    assert {n for n,m in repeated.items() if m>1}=={306,328}
    assert all((ca[m],c[m-1],cb[m-2])==(2,4,2) for m in (306,328))
    free=rows('free_witness_SAT.jsonl')
    assert len(free)==4
    for row in free:
        k,g,label=row['K'],row['g'],row['case']
        w=json.loads((E/f'lower_{label}_{k}_{g}.json').read_text())
        assert row['status']=='SAT' and row['T']==w['N']-2 and (w['A'],w['B'])==(row['A'],row['B'])
        validate(w['A'],w['B'],k,g,-1,row['T'],0,'global',False)
        if (k,g)==(2,3):
            starts=[0,6,24,72,132] if label=='free' else [0,6,33,51,158,202]
            assert sorted(x+y for x in starts for y in (0,2,4))==w['B']
        elif label=='refined':
            validate(w['A'],w['B'],k,g,25,row['T'],0,'global',False)
    suffix=json.loads((E/'suffix_audit.json').read_text())
    assert [(r['prefix'],r['require_isolated'],r['nodes'],r['sat']) for r in suffix]==[
        (250,False,10,'UNSAT'),(249,False,26,'SAT'),(70,True,332431,'UNSAT')]
    base=json.loads((E/'isolated_2_3_2.json').read_text())
    longer=json.loads((E/'lower_refined_2_3.json').read_text())
    assert (set(longer['A'])-set(base['A']),set(base['B'])-set(longer['B']))==({250,253},{250,254})
    assert set(base['A'])<=set(longer['A']) and set(longer['B'])<=set(base['B'])
    for r in suffix:
        if r['sat']=='SAT':
            validate(*r['witness'],2,3,-1,r['T'],0,'global',True)
            assert all({x for x in w if x<=r['prefix']}=={x for x in base[c] if x<=r['prefix']}
                       for w,c in zip(r['witness'],'AB',strict=True))
    boundary=json.loads((E/'suffix_boundary.json').read_text())
    assert (boundary['last_sat'],boundary['first_unsat'])==(40,41)
    assert [(v['prefix'],v['status'],v['nodes']) for v in boundary['native']]==[
        (40,'SAT',3404113),(41,'UNSAT',2316218)]
    for v in boundary['tests']:
        assert v['status']==('SAT' if v['prefix']==40 else 'UNSAT')
        if v['status']=='SAT':
            validate(*v['witness'],2,3,-1,258,0,'global',True)
    for p,n,m,vis,ev in table_rows('| 固定接頭辞の終端 p |'):
        p,n,m,vis,ev=[int(x.replace(',','')) for x in (p,n,m,vis,ev)]
        r=json.loads((E/f'suffix_profile_{p}.json').read_text())
        assert not r['clipped'] and not r.get('stopped',False)
        assert (r['greatest_T']+2,r['isolated_T']+2,r['nodes'],r['events'])==(n,m,vis,ev)
        for label,left,right in (('greatest_T','free_A','free_B'),('isolated_T','A','B')):
            validate(r[left],r[right],2,3,-1,r[label],0,'global',True)
            assert all({x for x in r[c] if x<=p}=={x for x in base[b] if x<=p}
                       for c,b in ((left,'A'),(right,'B')))
    p40=json.loads((E/'suffix_profile_40.json').read_text())
    assert sorted(s+h for s in (0,6,33,45,69,113,233) for h in (0,2,4))==p40['free_B']
    validate(p40['A'],p40['B'],2,3,72,293,0,'global',False)
    assert len(p40['A'])==len(p40['B'])==23 and max(abs(x-y) for x,y in zip(p40['A'],p40['B']))==72
    radii=json.loads((E/'suffix_radii.json').read_text())
    assert [r['N'] for r in radii]==[295,265,265] and [r['radius'] for r in radii]==[2,4,8]
    assert p40['wider']=={'4':263,'8':263} and p40['stage4_T']==-1
    for r in radii:
        a,b,T,H=r['A'],r['B'],r['N']-2,r['radius']
        validate(a,b,2,3,-1,T,0,'global',True)
        mixed=Counter(x+y for x in a for y in b)
        assert r['sat']=='SAT'
        for s,other,reported in zip((a,b),(b,a),r['essential'],strict=True):
            observed={str(v):[v+u for u in other if T//2<=v+u<=T and mixed[v+u]==1]
                      for v in s if v>=max(1,T//8) and all(v==u or abs(v-u)>H for u in s)}
            assert observed==reported and len(observed)>=2 and all(observed.values())
        if H==2:
            assert r['essential'][1]=={'263':[282],'267':[268]} and r['free_sat']=='SAT'
            assert r['free']==[p40['free_A'],p40['free_B']]
        else:
            mult=json.loads((E/f'suffix_stages_{H}.json').read_text())
            assert not mult['clipped'] and not mult.get('stopped',False)
            assert mult['isolated_T']==-1 and mult['nodes']==p40['nodes']
    from staged_branch import stage_counts
    staged=json.loads((E/'staged_branch.json').read_text())
    assert staged['seed'] in json.loads((E/'rank_2_3_9.json').read_text())['examples']
    assert stage_counts(*staged['seed'],179)==staged['stages']==[[4,6],[6,8],[10,12]]
    for r,N in zip(staged['records'],(222,256,256),strict=True):
        assert (r['isolated_T']+2,r['sat'],r['free_sat'])==(N,'SAT','SAT')
        validate(r['A'],r['B'],2,3,-1,N-2,0,'global',True)
        validate(r['free_A'],r['free_B'],2,3,-1,r['greatest_T'],0,'global',True)
        assert stage_counts(r['A'],r['B'],N-2)==r['stages'] and all(min(v)>=2 for v in r['stages'])
        assert all({x for x in w if x<=r['prefix']}=={x for x in v if x<=r['prefix']}
                   for w,v in zip((r['A'],r['B']),staged['seed'],strict=True))
    assert [r['stopped'] for r in staged['records']]==[False,True,True]
    assert all(staged['records'][1][c]==staged['records'][2][c] for c in ('A','B'))
    cut_audit=json.loads((E/'shift_prefix_audit.json').read_text())
    assert [cut_audit[key] for key in ('distinct_stored_pairs','bijections','cuts',
            'cuts_retaining_a_partner_above_X','color_bin_budgets')]==[242,945,39992,35357,3780]
    hypotheses=json.loads((E/'shift_hypotheses.json').read_text())
    from shift_hypotheses import weak, sidon, peak
    for label in ('absolute_shift','weak_not_strong'):
        w=hypotheses[label]
        assert peak(w['A'],w['B'])==w['K']==3
        if label=='absolute_shift':
            assert not weak(w['points'])
        else:
            assert weak(w['points']) and not sidon(w['points'])
    assert not weak(hypotheses['self_four']['starts']) and self_peak(hypotheses['self_four']['A'])==4
    assert peak(hypotheses['cross_four']['A'],hypotheses['cross_four']['B'])==4
    logs={'lean_full.log': ('sharp_upper','balanced_upper','rank_width','equality_classification','every_form_works'),
          'weakunion_lean.log': ('finite_endpoint','log_width','common_sparse_neighbors','many_isolated'),
          'sidon_lean.log': ('cannot_cover_17','extremal'),
          'blocks_lean.log': ('sidon_of_blocks',)}
    for name,theorems in logs.items():
        log=(E/name).read_text()
        assert 'error:' not in log and 'warning:' not in log and 'sorryAx' not in log
        assert all(f".{t}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log for t in theorems)
    assert (E/'drat_verification.txt').read_text().strip()=='s VERIFIED'
    print('archived Lean axiom reports and Sidon DRAT verification: checked')
    print('global two-tree comparisons:',len(cases))
    print('unconditioned SAT records:',dict(Counter(r['status'] for r in sat_rows)))
    print('additional 900 s standalone pair at N=124/125:',low['status'],hi['status'])
    print('frontier-conditioned SAT boundaries:',len(fixed),'+',len(tradeoff),'cross/self comparisons')
    print('K=3, g=2, d=3 independent relaxed upper:',extra_status)
    print('fixed prefixes 40/41, global N=318 and multiscale N=256 witnesses: verified')
    print('exact equality-class set comparisons:',len(rows('shape_audit.jsonl')))
    print('rank bounds without a self cap:',len(rows('rank_audit.jsonl')))
    print('small SAT membership assignments:',projection['assignments'])
    print('rank endpoints with redundant self cap:',len(caps_free))


if __name__=='__main__':
    verify()
