"""Replay the saved point sets and test the pencil and two subgroup outliers."""
import csv
import json
from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from pathlib import Path

import numpy as np
from subgroup_scan import CubicField

ROOT = Path(__file__).resolve().parent


def csv_rows(name):
    with (ROOT/name).open() as f:
        return list(csv.DictReader(f))


def verify_points():
    data = json.loads((ROOT/'exchange_points.json').read_text())
    rows = [r for r in csv_rows('local_search.csv') if r['method']=='exchange']
    assert len(rows) == len(data) == 15
    for row in rows:
        p,k = int(row['p']),int(row['k'])
        pts = np.array(data[f'{p},{k}'])
        assert len(np.unique(pts,axis=0)) == k and np.all((0<=pts)&(pts<p))
        expected = [int(row[name]) for name in ('holes','T','S','P')]
        maxima = []
        for order in (3,2):
            idx = np.array(list(combinations_with_replacement(range(k),order)))
            sums = np.sum(pts[idx],axis=1)%p
            if order==3:
                weights = np.where(idx[:,0]==idx[:,2],1,
                                   np.where(np.any(np.diff(idx)==0,axis=1),3,6))
            else:
                weights = np.where(idx[:,0]==idx[:,1],1,2)
            hist = np.bincount(sums @ [1,p,p*p],weights=weights,minlength=p**3)
            assert int(hist.sum())==k**order
            if order==3:
                maxima.append(int(np.sum(hist==0)))
            maxima.append(int(hist.max()))
        normals = [(x,y,1) for x,y in product(range(p),repeat=2)]
        normals.extend((x,1,0) for x in range(p))
        normals.append((1,0,0))
        maxima.append(max(np.bincount(pts @ n % p).max() for n in normals))
        assert maxima == expected


def verify_subgroups():
    rows = {(int(r['p']),int(r['q'])):r for r in csv_rows('subgroups.csv')}
    expected = {(p,q) for p in range(2,501)
                if all(p%i for i in range(2,isqrt(p)+1))
                for q in range(2*p,5*p+1)
                if (p**3-1)%q==0 and gcd(p-1,q)==1}
    assert rows.keys()==expected and len(rows)==31
    for p,q in [(211,481),(263,763),(149,721)]:
        row = rows[p,q]
        f = CubicField(p)
        h = f.subgroup(q)
        counts = Counter()
        for i in range(0,q,32):
            pts = (h[i:i+32,None,:]+h+h[0]).reshape(-1,3)
            keys,weights = np.unique(f.keys(pts,q),return_counts=True)
            counts.update(dict(zip(keys.tolist(),weights.tolist())))
        assert counts.pop(0,0)*q == int(row['R3zero'])
        assert max(counts.values()) == int(row['R3nz'])
        assert len(counts)+int(row['missing']) == (p**3-1)//q
        assert p-1-sum(key<p for key in counts)==int(row['missing_fixed'])


def verify_pencil():
    for p in (7,11,17,31):
        half,third = pow(2,-1,p),pow(3,-1,p)
        t = np.arange(p)
        for e in (1,2):
            def pair_slot(sign):
                return np.array((t, -half*t*t+sign*e*t, -third*t**3+sign*e*t*t)).T%p
            third_slot = np.array((t, half*t*t, -third*t**3)).T%p
            pair = (pair_slot(1)[:,None,:]+pair_slot(-1))%p
            x,y,z = pair.reshape(-1,3).T
            assert np.all((6*z-6*x*y-x**3)%p==0)
            vals = (pair[:,:,None,:]+third_slot).reshape(-1,3)%p
            assert int(np.sum(np.all(vals==0,axis=1))) == p-1
            X,Y,Z = vals.T
            generic = (2*Y+X*X)%p != 0
            hist = np.bincount(vals[generic] @ [1,p,p**2])
            assert hist.max()==2


if __name__=='__main__':
    verify_points()
    verify_subgroups()
    verify_pencil()
    print('Verified 15 exchanges, 31 subgroup orders, 3 ordered subgroup histograms, and 8 cubic examples.')
