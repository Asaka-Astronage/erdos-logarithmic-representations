"""Count differences directly, from archived masks and ordinary one-block examples."""
from collections import Counter
from pathlib import Path
import csv


def counts(p,q):
    return [max(sum(x+d in s for x in s) for s in (p,q)) for d in (1,2)]


def least_prime(m):
    return next(d for d in range(2,m+1) if m%d==0)


def neighbor_min(m):
    p=least_prime(m)
    return 1 if p==2 else m-3*(m//p)+2


def witness(m,w,r):
    L=m//w
    assert w>=2 and L>=2 and 1<=r<w
    stride=w*m
    p=set(range(0,stride,w))
    q={stride*j+s for j in range(L) for s in range(w)}
    for j in range(L-1):
        q.remove(stride*j+r)
        q.add(stride*j+w+r)
    n=m*m
    f=Counter(x+y for x in p for y in q)
    h=r; d=r+(L-1)*stride
    assert max(f)==n-1 and len(f)==n-1 and f[h]==0 and f[d]==2
    return counts(p,q)


if __name__=='__main__':
    archived=Path('../20261130-2228_scout_et/figures/census')
    cases=0
    for m in range(4,20):
        minimum=m; double=m
        with (archived/f'defect_{m}_0_1.csv').open() as f:
            for row in csv.DictReader(f):
                p,q=(set(map(int,row[k].split())) for k in ('P','Q'))
                a,b=counts(p,q); cases+=1
                minimum=min(minimum,a); double=min(double,max(a,b))
        assert minimum==neighbor_min(m)
        if m>=12:
            assert double>=m/4+2
        if m%4==0:
            assert double==m//4+2
        print('m, minimum for difference 1, minimum of maximum for 1 and 2:',m,minimum,double)
    checked=0;sharp=0
    for m in range(4,161):
        t=least_prime(m)
        if t<m:
            assert witness(m,t,1)[0]==neighbor_min(m)
            checked+=1
        if m%4==0 and m>=8:
            assert max(witness(m,4,2))==m//4+2
            sharp+=1
    print('Archived masks checked:',cases,'composite one-difference witnesses:',checked,'two-difference sharp examples:',sharp)
