"""Integer and Laurent-polynomial checks for one missing target without a support cap."""
from itertools import combinations
from collections import Counter,defaultdict

def shapes(a,maxdeg):
    for x in combinations(range(1,maxdeg+1),a-1):yield (0,)+x

def runs(s):
    out=[]
    for x in s:
        if not out or x!=out[-1][-1]+1:out.append([x,x])
        else:out[-1][-1]=x
    return out
def reflect(p):return tuple(p[-1]-v for v in p[::-1])
def peak(p):return max(Counter(x+y for x in p for y in p).values())
def autocorr(v):
    d=Counter()
    for x,i in v.items():
        for y,j in v.items():d[x-y]+=i*j
    return tuple(sorted((x,val) for x,val in d.items() if val))
def derivative(l,g,r,k,M):
    return {0:1,l:-1,l+g:1,M-r-k:-1,M-r:1,M:-1}

for a,b in ((2,3),(3,3),(3,4),(4,4)):
    n=a*b;count=both=0;longest=1;worst=1.
    example=None
    for p in shapes(a,n+a+b-b):
        for q in shapes(b,n+a+b-p[-1]-1):
            if p[-1]+q[-1]<n:continue
            f=sorted({x+y for x in p for y in q})
            if len(f)!=n or not(n<=f[-1] and f[-2]<n):continue
            h=next(i for i in range(n) if i not in f)
            e=f[-1]-n
            assert e<=a+b and 0<h<n
            g=sorted(x+y for x in reflect(p) for y in q)
            assert len(set(g))==n
            rf,rg=runs(f),runs(g)
            assert len(rf)==len(rg)<=3
            if p!=reflect(p) and q!=reflect(q):
                both+=1
                if example is None:example=(p,q,h,e)
                length=max(row[1]-row[0]+1 for rr in (rf,rg) for row in (rr[0],rr[-1]))
                longest=min(longest,length/n)
            count+=1;worst=min(worst,max(peak(p),peak(q))/min(a,b))
    print('actual outside',a,b,'shapes',count,'both asymmetric',both,'min edge-run ratio if both',round(longest,5),'min maxpeak/minsize',round(worst,5),'example',example)

# Long central interval model, all 3-run partners with boundary degree <=8.
M=36
table=defaultdict(list)
for l in range(1,8):
    for g in range(1,9-l):
        for r in range(1,8):
            for k in range(1,9-r):
                table[autocorr(derivative(l,g,r,k,M))].append((l,g,r,k))
pairs=0
for h in range(1,8):
    for e in range(1,8):
        f=(h,1,1,e)
        got=set(table[autocorr(derivative(*f,M))])
        want={f,(1,e,h,1)}
        assert got==want
        pairs+=len(got)
print('three-run long middles checked',28**2,'ordinary profiles with one exterior point',49,'homometric partners',pairs)
