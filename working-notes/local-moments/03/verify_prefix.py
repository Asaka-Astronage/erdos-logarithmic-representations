"""Check actual sets and uncompressed gluing equalities with integer arithmetic."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys


def verify(file):
    laws = json.loads(Path(file).read_text())
    N = max(map(int,laws))
    assert sorted(map(int,laws)) == list(range(1,N+1))
    common = {}
    atoms = comparisons = 0
    for n in range(1,N+1):
        tally = Counter()
        total = 0
        for mask,weight in laws[str(n)]:
            assert type(weight) is int and weight>0 and mask & 1 and mask.bit_length()<=n+1
            A = [i for i in range(n+1) if mask>>i&1]
            assert 1<=sum(i+j==n for i in A for j in A)<=4
            total+=weight
            atoms+=1
            for i in A[1:]:
                tally[i,i]+=weight
            for xy in combinations(A[1:],2):
                tally[xy]+=weight
        assert total>0
        for j in range(1,n+1):
            for i in range(1,j+1):
                value = tally[i,j]
                v0,w0 = common.setdefault((i,j),(value,total))
                assert v0*total==w0*value
                comparisons+=1
    print('K=4 M=1 rational prefix, N=',N,'positive atoms',atoms,'scope moments',comparisons)


def old_face():
    old = json.loads(Path('../02/trade_64.json').read_text())
    for h in (59,60):
        r = [sum(i+j==66 for i in A if i<=h for j in A if j<=h) for A in old]
        assert r == ([4,4,4,6,4,2,2,2] if h==59 else [4,4,4,6,6,4,2,2])
    print('old fixed moments: single target 66 accepts h=59; both parities fail at h=60')


if __name__=='__main__':
    for file in sys.argv[1:] or ['prefix66.json']:
        verify(file)
    old_face()
