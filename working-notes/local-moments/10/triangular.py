"""Count rooted sets of the size forced by the third moments in an odd cyclic group."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
import sys

def search(m,k):
    forbidden=set()
    for a,b in combinations_with_replacement(range(m),2):
        s=(a+b)%m
        mid=(s*pow(2,-1,m))%m
        if a!=b:
            forbidden.add(frozenset((a,b,mid))-{0})
        if a and b and s:
            forbidden.add(frozenset((a,b,s))-{0})
    back=[[] for _ in range(m)]
    for f in forbidden:
        j=max(f)
        back[j].append(sum(1<<i for i in f if i<j))
    hist=Counter()
    def extend(start,mask,n):
        hist[n]+=1
        if n==k:
            return tuple(i for i in range(m) if mask>>i&1)
        for x in range(start,m):
            if all(mask & tag != tag for tag in back[x]):
                witness=extend(x+1,mask|(1<<x),n+1)
                if witness: return witness
    candidate=extend(1,1,1)
    print(m,'size',k,'found',candidate,'visited',sorted(hist.items()),flush=True)
if __name__=='__main__':
    for arg in sys.argv[1:]:
        k=int(arg)
        search(comb(k+1,2),k)
