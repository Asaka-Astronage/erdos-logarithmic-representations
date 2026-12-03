"""Independent set-based checks of the fixed-moment hierarchy."""
from collections import Counter
from itertools import product, combinations_with_replacement
from pathlib import Path
import json


def counts(a, end):
    return Counter(i+j for i in a for j in a if 0<i+j<=end)


def check(data):
    k, start, rows = data['k'], data['start'], data['rows']
    end = start + 2*k-2
    fixed = {0,*range(start+1,end,2)}
    even = [start+2*j for j in range(k)]
    assert len(rows) == k
    labels = {}
    for row in rows:
        for vertex, u, v, a, b in row:
            assert 0<a<b<start and a%2 and b%2 and a not in labels and b not in labels
            labels[a] = (2*vertex,u)
            labels[b] = (2*vertex+1,v)
    assert {j for j,_ in labels.values()} == set(range(2*k))
    assert len(labels)==8*k
    coords=sorted(set(labels)|fixed)
    pairs=list(combinations_with_replacement(coords,2))
    def law_moments(sets):
        return [sum(i in a and j in a for a in sets) for i,j in pairs]
    passing = []
    allsets = []
    for bits in product([0,1], repeat=2*k):
        a = fixed|{x for x,(j,val) in labels.items() if bits[j]==val}
        r = counts(a,end)
        assert all(v<=3 for s,v in r.items() if s not in even)
        assert all(r[s]==2 for s in fixed if s)
        good={s for s in even if 1<=r[s]<=3}
        assert len(good)<k
        assert all(x==0 or x%2 for x in a)
        passing.append(good)
        allsets.append(a)
    target=law_moments(allsets)
    for deleted in even:
        chosen=[a for a,good in zip(allsets,passing) if set(even)-{deleted}<=good]
        assert len(chosen)==2**(k+1)
        assert all(z*len(allsets)==p*len(chosen) for z,p in zip(law_moments(chosen),target))
    # At the same free marginals problem, select just the first available
    # mirror pair on each row. Every designated even must be covered twice.
    witness=fixed|{x for row in rows for x in row[0][-2:]}
    r=counts(witness,end)
    assert max(r.values())<=3 and all(r[s]>0 for s in range(start,end+1))
    assert all(r[s]==2 for s in even)
    print(f'signed cycle {k}, M={start}, N={end}: {len(allsets)} real sets, {k} deletion laws, {len(pairs)} coordinates per law; common-support obstruction and integer control passed')


def verify():
    data=json.loads(Path(__file__).with_name('signed_cycles.json').read_text())
    assert [d['k'] for d in data]==[3,4,5]
    for d in data: check(d)


if __name__=='__main__':
    verify()
