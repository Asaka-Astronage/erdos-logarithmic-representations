"""Recount ordered even sums by point pairs and by the parity decomposition."""
from collections import Counter
from pathlib import Path
import json

def inspect(n,cap,points):
    a = set(points)
    assert 0 in a and len(a)==len(points) and all(0<=x<=n for x in a)
    sums = Counter(x+y for x in a for y in a)
    even = {x//2 for x in a if x%2==0}
    odd = {x//2 for x in a if x%2==1}
    for m in range(n+1):
        decomposed = sum(m-x in even for x in even) + sum(m-1-x in odd for x in odd)
        assert sums[2*m] == decomposed
    prefix = [sums[t] for t in range(0,n+1,2)]
    assert min(prefix)>0 and max(prefix)==cap
    assert sum(sums[t] for t in range(0,2*n+1,2))==len(even)**2+len(odd)**2
    return len(a),len(odd),sum(prefix),cap,max(sums[t] for t in range(0,2*n+1,2))

if __name__=='__main__':
    records = json.loads(Path(__file__).with_name('witnesses.json').read_text())
    mixed = next(row for row in records if row['N']==150 and 61 in row['A'])
    assert [(a,122-a) for a in mixed['A'] if 122-a in mixed['A']]==[(61,61)]
    print('N size odd_count within_prefix_pairs interval_cap all_even_peak')
    for r in records:
        print(r['N'],*inspect(r['N'],r['cap'],r['A']))
