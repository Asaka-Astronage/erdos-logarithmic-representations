"""Exhaustive terminal diagnostics and structure of all extremal pairs."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path


def features(a,b):
    def side(s):
        dif=Counter(y-x for x,y in combinations(s,2))
        sums=Counter(x+y for x,y in combinations_with_replacement(s,2))
        ap=max((next(i for i in range(2,len(s)+1) if x+i*(y-x) not in s)
                for x,y in combinations(s,2)),default=len(s))
        return ({
            'size':len(s),'delta':dict(sorted(dif.items())),
            'residues':{m:[sum(x%m==r for x in s) for r in range(m)] for m in (2,3,4,8)},
            'max_self':max(sums.values()),'longest_ap':ap
        },dif,sums)
    left,da,ua=side(a);right,db,ub=side(b)
    cross=Counter(x+y for x in a for y in b)
    energy=sum(n*(n-1)//2 for n in cross.values())
    assert energy==sum(da[i]*db[i] for i in da.keys() & db.keys())
    return dict(A=a,B=b,left=left,right=right,common_differences=sorted(da.keys()&db.keys()),
                collision_pairs=energy,rank_offsets=[x-y for x,y in zip(a,b)],
                unmatched=(a[len(b):],b[len(a):]),max_cross=max(cross.values()))


def classify(a,b,t,k,g,start):
    rows=[]
    for take_a,take_b in ((False,False),(True,False),(False,True),(True,True)):
        s=a+[t]*take_a
        q=b+[t]*take_b
        c=Counter(x+y for x in s for y in q)
        def exceeded(side):
            counts=Counter(x+y for x,y in combinations_with_replacement(side,2))
            return sorted(i for i,v in counts.items() if v>g)
        rows.append(dict(add=[int(take_a),int(take_b)],miss=c[t]==0 and t>=start,
                         cross=sorted(i for i,v in c.items() if v>k),
                         selfA=exceeded(s),selfB=exceeded(q)))
    return rows


def run():
    base=Path('evidence')
    out=[]
    for row in json.loads((base/'summary.json').read_text()):
        k,g,start,T=(row[i] for i in ('K','g','start','T'))
        suffix=f'_s{start}' if start else ''
        data=json.loads((base/f'main_{k}_{g}{suffix}.json').read_text())
        extremal=[features(a,b) for a,b in data['examples']]
        prefixes={(tuple(x for x in a if x<=T),tuple(x for x in b if x<=T)) for a,b in data['examples']}
        end=[dict(A=a,B=b,choices=classify(list(a),list(b),T+1,k,g,start)) for a,b in sorted(prefixes)]
        histogram=Counter(1*e['miss']+2*bool(e['cross'])+4*bool(e['selfA'])+8*bool(e['selfB'])
                          for p in end for e in p['choices'])
        if all(a!=b for a,b in prefixes):
            assert histogram=={int(f):v for f,v in row['failures'].items()}
        assert all(histogram) and row['extinction']==T+1
        out.append(dict(K=k,g=g,start=start,T=T,extremal=extremal,terminal=end))
    (base/'shapes.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    origins=[]
    canonical=lambda a,b:min((tuple(a),tuple(b)),(tuple(b),tuple(a)))
    source=next(r for r in out if (r['K'],r['g'],r['start'])==(2,2,0))
    ids={canonical(w['A'],w['B']):i+1 for i,w in enumerate(source['extremal'])}
    for row in out:
        if (row['K'],row['g'])!=(2,2):
            continue
        counts=Counter()
        for w in row['extremal']:
            a,b=w['A'],w['B']
            lo=min(a)+min(b)
            residual=row['start']-lo
            assert residual>=0
            aa=[x-min(a) for x in a]
            bb=[x-min(b) for x in b]
            e=row['T']-lo
            key=canonical([x for x in aa if x<=e],[x for x in bb if x<=e])
            extra=sum(x>e for x in aa+bb)
            counts[residual,ids.get(key,0),extra]+=1
        origins.append(dict(start=row['start'],N=row['T']+2,
                            classes=[dict(residual=s,base_id=j,extra=n,count=v)
                                     for (s,j,n),v in sorted(counts.items())]))
    (base/'delayed_cores.json').write_text(json.dumps(origins,indent=2)+'\n')
    ranked=[]
    for file in sorted(base.glob('pairrank_*.json')):
        if not file.stat().st_size:
            continue
        row=json.loads(file.read_text())
        if row['stopped'] or row['clipped']:
            continue
        a,b=row['A'],row['B']
        t=row['best_T']+1
        # For a closed solution the spare site t might already be used.
        ranked.append(dict(K=row['K'],g=row['g'],d=row['d'],T=t-1,shape=features(a,b),
                           terminal=classify([x for x in a if x<t],[x for x in b if x<t],
                                             t,row['K'],row['g'],0)))
    (base/'rank_shapes.json').write_text(json.dumps(ranked,separators=(',',':'))+'\n')


if __name__=='__main__':
    run()
