"""Exact signed sparse autocorrelation signatures for an interval with one hole and one double."""
from collections import Counter,defaultdict

def signature(n,h,d):
    # (z-1)(F F* - J_n^2), after cancelling the profile-independent central term.
    c=Counter()
    end=n-1
    for x,sign in ((d,1),(end-d,1),(h,-1),(end-h,-1)):
        c[n+x]+=sign
        c[x]-=sign
    k=abs(d-h)
    for x in (end-k,end+k):
        c[x+1]-=1
        c[x]+=1
    return tuple(sorted((i,a) for i,a in c.items() if a))

def classes(n,step):
    prof=defaultdict(list)
    for h in range(1,n-1):
        for d in range(h%step,n-1,step):
            if d==0 or d==h or (h,d)>(n-1-h,n-1-d):continue
            prof[signature(n,h,d)].append((h,d))
    return [group for group in prof.values() if len(group)>1]

if __name__=='__main__':
    for n in range(4,36):
        cases=classes(n,1)
        print(n,len(cases),cases[:3])
    for m in range(2,36):
        cases=classes(m*m,m)
        print('square',m,len(cases),cases[:3])
