"""All archived square one-scar masks against the coprime-displacement formula."""
import csv
from math import gcd
from pathlib import Path
out=Path('../20261130-2228_scout_et/figures/census')
total=0
for m in range(4,20):
    path=out/f'defect_{m}_0_1.csv'
    if not path.is_file():continue
    got=set()
    for r in csv.DictReader(path.open()):
        if gcd(abs(int(r['holes'])-int(r['duplicates']))//m,m)!=1:continue
        p,q=(tuple(map(int,r[x].split())) for x in ('P','Q'))
        if p[-1]>q[-1]:p,q=q,p
        got.add((p,q))
    want=set()
    for left in range(1,m-1):
        for right in range(left,m-1):
            if gcd(right-left+1,m)!=1:continue
            for e in (-1,1):
                want.add((tuple(range(m)),tuple(j*m+e*(left<=j<=right) for j in range(m))))
    assert got==want,(m,len(got),len(want))
    total+=len(got)
    print('m',m,'coprime-displacement full count',len(got))
print('total',total)
