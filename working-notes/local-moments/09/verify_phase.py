"""Enumerate exactly by intersecting allowable open phase intervals at each insertion."""
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
import json


def phase_sets(n):
    limit = [(F(0),F(1))]
    windows = {i:[(F(5*k+2,5*i),F(5*k+3,5*i)) for k in range(i)] for i in range(1,n+1)}
    def go(i, points, cells):
        if i>n:
            yield points, sum(cells[0], F(0))/2
            return
        yield from go(i+1,points,cells)
        narrowed = [(max(lo,a), min(hi,b)) for lo,hi in cells for a,b in windows[i] if max(lo,a)<min(hi,b)]
        if narrowed:
            yield from go(i+1,points+(i,),narrowed)
    yield from go(1,(0,),limit)


def check():
    data=json.loads(Path(__file__).with_name('phase_cut.json').read_text())
    M,N=data['M'],data['N']
    count=0
    scores=[]
    witnesses={}
    for points,angle in phase_sets(N):
        r=Counter(i+j for i in points for j in points)
        scores.append(sum(w*int(j in points)*(1-r[s]//2 if flag==0 else (r[s]+1)//2-1)
                          for s,j,flag,w in data['terms']))
        count+=1
        for n in (N-2,N-1,N):
            if n not in witnesses and all(int(s>=M)<=r[s]<=3 for s in range(1,n+1)):
                witnesses[n]=(tuple(i for i in points if i<=n),angle)
    assert max(scores)==data['maximum']==-1
    assert all(1<=s<=N and 0<=j<=s and w>0 and (flag==0 or (flag==1 and s>=M))
               for s,j,flag,w in data['terms'])
    print('phase terminal masks',count,'maximum',max(scores),'integer controls',witnesses)
    assert 19 in witnesses and 20 not in witnesses
    return witnesses


def check_one():
    laws=json.loads(Path(__file__).with_name('phase_one.json').read_text())
    # Rational angles with denominator at most 200; record only phase patterns.
    attainable={sum(1<<i for i in range(1,21) if 2*q<5*(i*p%q)<3*q)|1
                for q in range(1,201) for p in range(q)}
    prev={}
    count=0
    for n in range(1,21):
        atoms=laws[str(n)]
        total=sum(w for _,w in atoms)
        for mask,w in atoms:
            assert 0<mask<1<<(n+1) and mask&1 and w>0
            assert any(mask&pattern==mask for pattern in attainable)
            A=[i for i in range(n+1) if (mask>>i)&1]
            assert int(n>=10)<=sum(i+j==n for i in A for j in A)<=3
        for i in range(1,n+1):
            val=F(sum(w for mask,w in atoms if (mask>>i)&1),total)
            assert prev.setdefault(i,val)==val
        count+=len(atoms)
    print('phase degree one, all 20 rows, positive atoms',count,'singleton comparisons',210)


def price_quadratic(filename):
    data=json.loads(Path(__file__).with_name(filename).read_text())
    N=20
    mode=data['mode']
    rows={int(n):Counter(dict(terms)) for n,terms in data['rows'].items()}
    masks=[sum(1<<a for a in points) for points,_ in phase_sets(N)]
    forbidden=[]
    for i in range(1,N+1):
        for j in range(i+1,N+1):
            c=(1<<i)|(1<<j)
            if not any(x&c==c for x in masks):
                forbidden.append(c)
    # Early rows can use masks that have no common phase. Restore every column
    # before pricing, by moving a penalty for jointly impossible pairs to the anchor.
    last=max(rows)
    if mode!='all':
        for n in range(1,last):
            penalty=1+sum(abs(w) for w in rows[n].values())
            for c in forbidden:
                if c<(1<<(n+1)):
                    rows[n][c]+=penalty
                    rows[last][c]-=penalty
    total=Counter()
    for row in rows.values():
        total.update(row)
    assert total[0]<0 and all(w==0 for c,w in total.items() if c)
    checked=0
    for n,row in rows.items():
        s=min(n,N)
        assert all(c<(1<<(s+1)) and not c&1 and c.bit_count()<=2 for c in row)
        if n==last or mode=='all':
            candidates={x&((1<<(s+1))-1) for x in masks}
            for mask in candidates:
                A={i for i in range(s+1) if mask&(1<<i)}
                r=sum(s-i in A for i in A)
                if n>N or int(s>=10)<=r<=3:
                    assert sum(w for c,w in row.items() if mask&c==c)>=0
                    checked+=1
        else:
            vals=[0]*(1<<s)
            for c,w in row.items():
                vals[c>>1]=w
            for i in range(s):
                stride=1<<i
                for start in range(stride,1<<s,2*stride):
                    for k in range(start,start+stride):
                        vals[k]+=vals[k-stride]
            rs=bytearray(1<<s)
            for k,v in enumerate(vals):
                if k:
                    bit=k & -k
                    old=k^bit
                    i=bit.bit_length()
                    rs[k]=rs[old]+(2*i==s)+2*(((2*old+1)>>(s-i))&1)
                if int(s>=10)<=rs[k]<=3:
                    assert v>=0
                    checked+=1
    print('phase degree two',mode,'full row/atom checks',checked,'constant',total[0])

if __name__=='__main__':
    check()
