"""Count edge representations at moving cuts, directly and by integer inequalities."""
from itertools import combinations
from math import pi, asin, sqrt
from collections import Counter

def weight(a,b,N,h):
    n = a+b
    lo = max(N,a+1,4*b//5+1,(n+3*h)//2+1)
    hi = min(2*N-1,b,(n+4*h)//2)
    return max(0,hi-lo+1)

def direct(A,N,h):
    return sum(1 for l in range(N,2*N) for a,b in combinations(sorted(A),2)
               if a<l<=b and 4*b<5*l and 2*l-4*h<=a+b<2*l-3*h)

def quadratic_model(N):
    return sorted({int(pi*j*j/16) for j in range(1,int(sqrt(80*N/pi))+1)
                   if int(pi*j*j/16)<4*N})

def edge_count(A,N,h):
    # Only a<2N, b<5N/2 can contribute.
    return sum(weight(a,b,N,h) for a,b in combinations(A,2) if a<2*N and 2*b<5*N)

def check_windows():
    cases = 0
    for mask in range(1<<10):
        A=[i for i in range(10) if mask>>i&1]
        for N,h in ((3,1),(4,2),(6,1)):
            assert direct(A,N,h)==edge_count(A,N,h)
            cases += 1
    print('moving-cut count, independent subset checks',cases)
    print('limit from the prescribed profile',4*asin(1/4)/pi)
    for N in (1024,4096,16384,65536):
        A=quadratic_model(N)
        row=[]
        for h in (2,8,int(N**(1/3))):
            n=edge_count(A,N,h)
            row.append((h,n,round(n/(N*h),6)))
        print('quadratic profile control N, (width,count,mean)',N,row)

def bounded_prefixes():
    # Ordered prefix caps hold up to the listed endpoint; the high band and all
    # second-window target sums used here stay inside this prefix.
    families=[(0,[0]),(5,[0,1,3,5]),(12,[0,1,2,5,8,11]),(55,[0,1,2,4,5,7,11,16,19,24,32,40,45,53]),
              (69,[0,1,3,4,5,6,10,15,17,23,31,39,47,55,63])]
    for cap,(end,A) in enumerate(families,1):
        A=set(A)
        assert all(1<=sum(n-a in A for a in A)<=cap for n in range(end+1))
        ntests=bad=low_only=sites=empty=0
        for l in range(4,(end+1)//4+1):
            Y={x for x in A if l<=x<4*l}
            U=Counter(a+b for a,b in combinations(Y,2))
            safe={x for x in range(l) if all(U[x+y]<4 for y in Y if 2*l<=x+y<4*l)}
            assert (A & set(range(l)))<=safe
            potential={x+y for x in safe for y in Y}
            actual={x+y for x in A if x<l for y in Y}
            for h in range(1,l//4+1):
                J=set(range(2*l-4*h,2*l-3*h))
                t=len(A & set(range(l-4*h,l)))
                miss=len(J-potential)
                assert miss<=len(J-actual)<=t*(t+1)//2
                ntests+=1
                sites+=h
                bad+=miss
                low_only+=len(J-actual)
                empty+=not t
        print('prefix endpoint / windows, sites, without safe mix, without actual mix, empty tails',
              end,ntests,sites,bad,low_only,empty)
if __name__=='__main__':
    check_windows()
    bounded_prefixes()
