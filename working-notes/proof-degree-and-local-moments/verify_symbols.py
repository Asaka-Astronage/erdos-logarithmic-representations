"""Direct checks in the square-zero algebra, independent of the commutator estimates."""
from collections import defaultdict
from itertools import combinations
from math import comb
def masks(N,s):
    return (sum(1<<(i-1) for i in t) for t in combinations(range(1,N+1),s))
def packets(n,k):
    edges=[(1<<(i-1))|(1<<(n-i-1)) for i in range(1,(n+1)//2)]
    return [sum(t) for t in combinations(edges,k)]
def check_rank(N,K,M,b,expected_extra):
    prime=101
    lists={n:packets(n,K) for n in range(M,N+1)}
    piv={};count=0
    for n,blocks in lists.items():
        for s in masks(N,b):
            count+=1
            row={u|s:1 for u in blocks if not u&s}
            while row:
                m=max(row); c=row[m]
                if m not in piv:
                    inv=pow(c,-1,prime);piv[m]={j:v*inv%prime for j,v in row.items()};break
                for j,v in piv[m].items():
                    a=(row.get(j,0)-c*v)%prime
                    if a:row[j]=a
                    else:row.pop(j,None)
    assert b<=2*K
    expected=comb(N-M+1,2) if b==2*K else 0
    if expected:
        # At multiplier degree 2K the Koszul columns are independent because
        # distinct leading forms have disjoint weights and are nonzero.
        assert all(lists.values())
    defect=count-len(piv)
    assert defect-expected==expected_extra,(N,K,M,b,defect,expected)
    print('map rank mod',prime,':',N,K,M,b,count,len(piv),'Koszul',expected,'extra',expected_extra)
def check_comm(N,K,M,b):
    from fractions import Fraction
    from math import prod
    cols={n:packets(n,K) for n in range(M,N+1)}
    largest=0
    for n,P in cols.items():
        L=(n-1)//2
        bound=(prod(range(1,2*K,2))*(comb(b+2*K,2*K)-comb(b,2*K))/(L-K+1)
               +2*K*K*comb(b,2)*comb(b//2,K-1)/L)
        for s in masks(N,b):
            diff=defaultdict(int)
            for m,Q in cols.items():
                if m==n:continue
                for x in P:
                    for y in Q:
                        if not x&s and y&(x|s)==y:diff[m,(x|s)^y]+=1
                        if y&s==y and not x&(s^y):diff[m,(s^y)|x]-=1
            value=Fraction(sum(map(abs,diff.values())),len(P))
            assert float(value)<=bound
            largest=max(largest,value)
    print('exact maximal off-diagonal absolute row sum',N,K,M,b,largest)
if __name__=='__main__':
    check_rank(5,2,5,1,4)
    check_rank(18,2,16,3,0)
    check_rank(18,2,16,4,1)
    check_rank(22,2,20,4,0)
    check_rank(20,3,18,2,0)
    check_comm(15,2,12,2)
