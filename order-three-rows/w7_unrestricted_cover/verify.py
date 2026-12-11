"""Independent reconstruction from unordered triples and plane normals."""
from pathlib import Path
from itertools import combinations, product
from fractions import Fraction
from math import comb
import json
import csv
import numpy as np
from autopsy import uniform_moment
from hybrid import points as hybrid_points

HERE = Path(__file__).resolve().parent

def alternate_normals(p):
    return ([(a,b,1) for a,b in product(range(p),repeat=2)]
            + [(a,1,0) for a in range(p)] + [(1,0,0)])

def recount(p, pts):
    pts = np.array(pts)
    n, k = p**3, len(pts)
    ids = np.array([p**2,p,1])
    assert len(np.unique(pts@ids)) == k and pts.min()>=0 and pts.max()<p
    r = np.zeros(n,dtype=np.int32)
    for i,a in enumerate(pts):
        j,l = np.triu_indices(k-i)
        sums = (a + pts[i+j] + pts[i+l])%p
        w = np.where((j == 0) & (l == 0),1,np.where((j == l) | (j == 0),3,6))
        np.add.at(r,sums@ids,w)
    assert r.sum() == k**3
    b = np.bincount((((pts[:,None]+pts)%p)@ids).ravel(),minlength=n)
    counts = np.array([np.bincount(pts@normal%p,minlength=p) for normal in alternate_normals(p)])
    return r,b,counts

def check_random():
    p,n,k = 3,27,3
    xyz = np.indices((p,)*3).reshape(3,-1).T
    ids = np.array([9,3,1])
    total = 0
    for pts in combinations(xyz,k):
        a = np.array(pts)
        sums = (a[:,None,None]+a[None,:,None]+a[None,None,:])%p
        r = np.bincount((sums@ids).ravel(),minlength=n)
        total += n*int(r@r) - k**6
    assert Fraction(total,comb(n,k)) == (n-1)*uniform_moment(p,k)

def main():
    check_random()
    spectra = np.load(HERE/'spectra.npz')
    aut = {r['label']:r for r in json.loads((HERE/'autopsy.json').read_text())}
    def saved(p,pts,label):
        r,b,hist = recount(p,pts)
        rec = aut[label]
        for v,field in [(r,'triple_hist'),(b,'pair_hist'),(hist,'plane_hist')]:
            assert np.bincount(v.ravel()).tolist() == rec[field]
        cert = spectra[label]
        for normal,planes in zip(alternate_normals(p),hist):
            scale = next(v for v in normal if v)
            x,y,z = np.array(normal)*pow(scale,-1,p)%p
            index = p*y+z if x else (p*p+z if y else p*p+p)
            assert np.array_equal(cert[index],planes[np.arange(p)*scale%p])
        assert p**3*int(np.square(r,dtype=np.int64).sum())-len(pts)**6 == rec['sum_nonzero_six']
    w5 = json.loads((HERE.parent/'w5_nonpoisson_cover/exchange_points.json').read_text())
    for key,pts in w5.items():
        p,k = map(int,key.split(','))
        saved(p,pts,f'w5_{p}_{k}')
    for rec in json.loads((HERE.parent/'w6_exp_moment_rows/rows.json').read_text()):
        p,m = rec['p'],rec['m']
        for kind,ids in [('free',rec['free']['points']),('union',np.unique(rec['exact']['factors']))]:
            saved(p,np.column_stack(np.unravel_index(ids,(p,)*3)),f'w6_{kind}_{p}_{m}')
    print('Uniform expectation checked against all 2,925 three-point subsets at p=3.')
    print('35 archived rows verified by unordered-triple enumeration and all-plane histograms.')
    summaries = []
    def new_row(row,method,pts,ref):
        p = row['p']
        r,b,h = recount(p,pts)
        r64 = r.astype(np.int64)
        assert int(r64@r64) == ref['energy'] and int(r.max()) == ref['peak']
        assert np.count_nonzero(r == 0) == ref['holes'] and b.max() == ref['pair_peak']
        assert abs(r.var()/r.mean() - ref['v_ratio']) < 1.e-10
        if 'triple_hist' in ref:
            assert np.bincount(r).tolist() == ref['triple_hist']
        if 'plane_cap' in ref:
            assert ref['plane_cap'] == h.max()
        return dict(p=p,c=row['c'],seed=row.get('seed',''),method=method,k=len(pts),
                    holes=ref['holes'],maxR2=int(b.max()),maxPlane=int(h.max()),maxR3=int(r.max()))
    for name in ['scaling','extended','curve_union','hybrid','repair']:
        for line in (HERE/(name+'.jsonl')).read_text().splitlines():
            row = json.loads(line)
            if name == 'curve_union':
                pts = []
                for s,m,u in zip(row['sizes'],row['matrices'],row['translations']):
                    t = np.arange(s)
                    pts.extend((np.column_stack((t,t*t,t**3))@np.array(m).T+u)%row['p'])
                summaries.append(new_row(row,name,pts,row))
            elif name == 'hybrid':
                pts = hybrid_points(row['p'],row['k'],row['seed'])
                summaries.append(new_row(row,name,pts,row))
            elif name == 'repair':
                summaries.append(new_row(row,name,row['points'],row))
            else:
                for method in ['holes','energy']:
                    summaries.append(new_row(row,method,row[method]['points'],row[method]))
    with (HERE/'verified_caps.csv').open('w') as out:
        writer = csv.DictWriter(out,fieldnames=summaries[0])
        writer.writeheader()
        writer.writerows(summaries)
    print(len(summaries),'new witnesses verified, including 12 affine-curve unions, 27 hybrid samples and 3 repaired covers.')

if __name__=='__main__':
    main()
