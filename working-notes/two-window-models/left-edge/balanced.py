"""Exact difference-collision identity, cut lengths, and a marginal-law control."""
from itertools import combinations
from collections import Counter
from math import comb, pi

def collisions(A):
    A=sorted(A)
    diffs=Counter(b-a for a,b in combinations(A,2))
    U=Counter(a+b for a,b in combinations(A,2))
    left=sum(comb(v,2) for v in diffs.values())
    diag=sum(U[2*a] for a in A)
    right=2*sum(comb(v,2) for v in U.values())+diag
    assert left==right
    D=sum(v-1 for v in diffs.values())
    assert D<=left
    M=max(A)-min(A)+1 if A else 1
    for h in (1,2,5,1+M//16):
        assert h*h*len(A)**2 <= (M+h-1)*(h*len(A)+h*(h-1)+2*h*D)
    return len(A),D,max(U.values(),default=0),sum(v>=2 for v in U.values())

def check_cuts():
    total=0
    for N in range(4,28,2):
        A=range(N,5*N//2)
        S={}
        for a,b in combinations(A,2):
            S.setdefault(a+b,[]).append(a)
        for n,starts in S.items():
            if len(starts)<2:
                continue
            small=min(starts[0],starts[1])
            for L in range(n//4+1,n//4+1+N//8):
                assert 2*L<=n<4*L and L<=small
                total+=1
    return total

if __name__=='__main__':
    for mask in range(2**12):
        collisions(i for i in range(12) if mask>>i&1)
    print('difference identities on subsets, cut incidences',2**12,check_cuts())
    for N in (1024,4096,16384,65536):
        A={int(pi*j*j/16) for j in range(int((16*3*N/pi)**0.5)+2)}
        print('profile control N,size,D,peak,targets with >=2',N,*collisions(a for a in A if N<=a<5*N/2))
    # Three equally weighted target types. At U=4 take two central marks,
    # at either U=1 take one outer mark. Conditional sampling inside each
    # region restores the full arcsine marginal.
    law=[(4,2),(1,0),(1,0)]
    assert sum(u for u,b in law)==6 and sum(b for u,b in law)==2
    assert sum(u==1 and b==0 for u,b in law)==sum(b for u,b in law if u==4)
    print('marginal control (U,central)',law)
