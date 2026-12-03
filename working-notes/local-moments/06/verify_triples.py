"""Replay implication certificates by filtering all assignments and check the four-bit trade."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
from operator import add


def truth_tables(k,m,n):
    # Membership of both endpoints is an event of the same bit-vector algebra
    # as the upper cap. Compute the exact-count truth tables by disjoint cases.
    size=1<<n
    cube=(1<<size)-1
    bit={}
    for j in range(1,n+1):
        run=1<<(j-1)
        stripe=((1<<run)-1)*(cube//((1<<(2*run))-1))
        bit[-j]=stripe
        bit[j]=cube^stripe
    counts=[cube]+[0]*k
    events=[(2,bit[n])]
    for i in range(1,(n+1)//2):
        events.append((2,bit[i]&bit[n-i]))
    if n%2==0: events.append((1,bit[n//2]))
    for add,hit in events:
        counts=[(v&~hit)|((counts[i-add]&hit) if i>=add else 0) for i,v in enumerate(counts)]
    return sum(counts[int(n>=m):]),bit


def verify_prefixes():
    for m,end in [(4,16),(5,20)]:
        proof=json.loads(Path(f'cubic_3_{m}_{end}.json').read_text())
        tables={s:truth_tables(3,m,s) for s in range(1,end+1)}
        live={s:r[0] for s,r in tables.items()}
        for j,(s,e) in enumerate(proof):
            assert len(e)<=3 and (not e)==(j==len(proof)-1)
            indices={abs(i) for i in e}
            assert len(indices)==len(e) and all(1<=i<=s for i in indices)
            def support(row):
                v=live[row]
                for lit in e: v &= tables[row][1][lit]
                return v
            assert not support(s)
            if e:
                for row in range(max(indices),end+1):
                    live[row]^=support(row)
        cert=json.loads(Path(f'farkas3_{m}_{end}.json').read_text())
        aggregate=Counter(); checked=0; terms=0
        for target,poly in cert['dual'].items():
            n=int(target); size=1<<n
            values=[0]*size
            for c,v in poly:
                assert c==sorted(set(c)) and len(c)<=3 and all(1<=i<=n for i in c)
                aggregate[tuple(c)]+=v
                values[sum(1<<(i-1) for i in c)]+=v; terms+=1
            # Subset zeta transform computes the full polynomial at each Boolean point.
            for j in range(n):
                width=1<<j
                for off in range(width,size,2*width):
                    values[off:off+width]=map(add,values[off-width:off],values[off:off+width])
            allow=tables[n][0].to_bytes((size+7)//8,'little')
            assert all(v>=0 or not (allow[i//8]>>(i%8)&1) for i,v in enumerate(values))
            checked+=tables[n][0].bit_count()
        assert aggregate[()]==-1 and all(c==() or v==0 for c,v in aggregate.items())
        print('direct cubic Farkas check:',len(cert['steps']),'used steps,',terms,'terms,',checked,'admissible atom/row incidences, constant -1')
        # An actual set at the preceding endpoint is a positive control for every moment degree.
        parents=[(0,)]
        for s in range(1,end+1):
            children=[]
            for old in parents:
                for new in (old,old+(s,)):
                    r=sum(x+y==s for x in new for y in new)
                    if int(s>=m)<=r<=3: children.append(new)
            if s==end: assert parents and not children; witness=parents[0]
            parents=children
        print('cubic prefix M,N',m,end,'steps',len(proof),'preceding integer atom',witness)


def verify_trade():
    pairs=[(232,279),(188,323),(240,271),(182,329),
           (237,275),(218,294),(181,331),(208,304)]
    sites=sorted({x for e in pairs for x in e})
    assert len(sites)==16
    states=[[],[]]
    for a,b,c,d in product((0,1),repeat=4):
        patterns=[(a,b),(1-a,1-b),(c,d),(1-c,1-d),
                  (a,b),(1-a,1-b),(c,1-d),(1-c,d)]
        pts={0}|{i for pair,flags in zip(pairs,patterns) for i,flag in zip(pair,flags) if flag}
        counts=Counter(i+j for i in pts for j in pts)
        assert all(v<=3 for s,v in counts.items() if 1<=s<=510)
        assert counts[511]==2*((a==b)+(c==d)) and counts[512]==2*((a==b)+(c!=d))
        assert (1<=counts[511]<=3)!=(1<=counts[512]<=3)
        states[(a+b+c+d)%2].append(pts)
    for degree in range(4):
        for c in combinations(sites,degree):
            freq=[sum(set(c)<=s for s in side) for side in states]
            assert freq[0]==freq[1]
    assert all(any(i+j==511 for i in s for j in s) for s in states[1])
    assert all(any(i+j==512 for i in s for j in s) for s in states[0])
    print('opposite parity prefix 511/512: 16 atoms, 697 moments through degree three agree')
    for k in range(2,11):
        h=k//2
        for t in range(0,h+5):
            for diag in (0,1):
                r=2*t+diag
                from math import prod
                if k%2==0:
                    u=t+diag
                    f=prod(u-i for i in range(1,h+1))*(u-1 if h%2 else 1)
                else:
                    f=prod(t-i for i in range(1,h+1))*(t-1+diag if h%2 else t+1-diag)
                assert f>=0 and (f==0)==(1<=r<=k)
    print('covered-row polynomial zero sets: K=2..10 verified on all levels up to floor(K/2)+4')
