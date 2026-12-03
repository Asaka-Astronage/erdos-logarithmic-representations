"""Small DFTs. Compare the true cyclic quadratic graphs, their plane Fourier transform and the narrow-band error."""
import cmath,itertools,json,math,random
from collections import Counter
def leverage(p):
    e=[cmath.exp(2j*math.pi*i/p) for i in range(p)]
    tested=0;least=1e25;example=None
    for t in range(1,5):
        for subset in itertools.combinations(range(1,p),t-1):
            pts=[0,*subset]
            for coeff in itertools.product((1,-1),repeat=t-1):
                a=[1,*coeff];total=sum(a)
                if not total:continue
                v=[abs(sum(w*e[(k*x)%p] for x,w in zip(pts,a)))**2 for k in range(p//2+1)]
                for L in (1,2,3,p//2):
                    ratio=t*(v[0]+2*sum(v[1:L+1]))/((L+1)*total**2)
                    assert ratio>=1-1e-8
                    if ratio<least:least=ratio;example=[pts,a,L]
                    tested+=1
    return dict(case='sparse_leverage',p=p,trials=tested,least=least,witness=example)
def transform(p):
    e=[cmath.exp(2j*math.pi*i/p) for i in range(p)]
    roots=[cmath.exp(2j*math.pi*i/(p*p)) for i in range(p*p)]
    rng=random.Random(1801+p);worst_l4=0;worst_err=0;matches=0
    branches=[(1,3,0),(2,5,1),(3,0,6),(1,0,0)]
    for l in range(1,1+p//3):
        A=[];B=[]
        t=l/p
        for a,b,c in branches:
            sam=[(a*x*x+b*x+c)%p for x in range(p)]
            line=[sum(e[(h*x+l*y)%p] for x,y in enumerate(sam)) for h in range(p)]
            twisted=[sum(e[(h*x+l*y)%p]*roots[l*x] for x,y in enumerate(sam)) for h in range(p)]
            frac=sum(abs(g-h)**4 for g,h in zip(line,twisted))/(p**3*t**4)
            worst_l4=max(worst_l4,frac);A.append(line);B.append(twisted)
            assert max(abs(abs(z)-math.sqrt(p)) for z in line)<1e-9
        for m in [1,2,5,9]:
            edges=[(rng.randrange(len(A)),rng.randrange(len(A)),rng.randrange(2)) for _ in range(m)]
            square=0
            for h in range(p):
                true=sum(B[i][h]*B[j][h]*roots[(l+p*h)*carry%(p*p)] for i,j,carry in edges)
                flat=sum(A[i][h]*A[j][h]*e[h*carry%p] for i,j,carry in edges)
                square+=abs(true-flat)**2
                if l==1 and h in (0,2,p-1):
                    direct=0j
                    for i,j,c0 in edges:
                        a,b,c=branches[i];d,g,k=branches[j]
                        for x in range(p):
                            for y in range(p):
                                z=(x+y+c0+p*((a*x*x+b*x+c)%p+(d*y*y+g*y+k)%p))%(p*p)
                                direct+=roots[(l+h*p)*z%(p*p)]
                    assert abs(true-direct)<1e-8;matches+=1
            worst_err=max(worst_err,square/(p**3*t*t*m*m))
    return dict(case='cyclic_graph_fourier',p=p,direct_targets=matches,max_l4_error_over_p2_beta4=worst_l4,max_product_error_over_p2_m2_beta2=worst_err)
if __name__=='__main__':
    for p in (7,11,17):print(json.dumps(leverage(p),separators=(',',':')),flush=True)
    for p in (7,11,17,23,31):print(json.dumps(transform(p),separators=(',',':')),flush=True)
