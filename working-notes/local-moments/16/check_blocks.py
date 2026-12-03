"""Verify each block with ordered sums and uncompressed integer moment tables."""
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path
import gzip,json,sys

def check(file):
    path=Path(file)
    raw=gzip.decompress(path.read_bytes()) if path.suffix=='.gz' else path.read_bytes()
    doc=json.loads(raw)
    h,N=doc['seam'],doc['end']
    laws=doc['laws']
    assert set(map(int,laws))=={*range(2,h+1),N}
    shared={}; counters=Counter(); atoms=0
    for s in [N,*range(2,h+1)]:
        den=0; tally=Counter()
        ids=range(h+1,N+1) if s==N else [s]
        for mask,w in laws[str(s)]:
            m=int(mask)
            assert 0<m<1<<(s+1) and m&3==3 and type(w) is int and w>0
            pts=[i for i in range(s+1) if m>>i&1]
            sums=Counter(i+j for i in pts for j in pts)
            assert all(1<=sums[t]<=4 for t in ids)
            if s==N:
                for t,n in sums.items():counters[t]+=n*w
            for i in pts:tally[i,i]+=w
            for c in combinations(pts,2):tally[c]+=w
            den+=w;atoms+=1
        assert den
        for i in range(s+1):
            for j in range(i,s+1):
                v=tally[i,j]
                u,d=shared.setdefault((i,j),(v,den))
                assert v*d==u*den
        if s==N: total=den
    interval=[];tail=[]
    for i in range(N+1):
        v=0
        for j in range(i,N+1):
            v+=shared[j,j][0];bound=isqrt(4*(2*(j-i+1)-1))
            if v>bound*total:interval.append((i,j))
    for s in range(N+1,2*N+1):
        if counters[s]>4*total:tail.append(s)
    print(f'K4 M1 seam={h}, end={N}: {atoms} weighted atoms, {len(laws[str(N)])} in joint tail; all {len(shared)} distinct moments; interval / terminal cut violations {interval} / {tail}.')
    return interval,tail
if __name__=='__main__':
    for f in sys.argv[1:]:check(f)
