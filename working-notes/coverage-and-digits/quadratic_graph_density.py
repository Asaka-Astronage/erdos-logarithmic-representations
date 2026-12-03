"""Exact row counts for lifted parabolas, conjugate root intervals, and the inverse formula."""
import json

def run(p,a,b,lin):
    A=[a*x*x%p for x in range(p)]
    B=[(b*y*y+lin*y)%p for y in range(p)]
    holes=peak=0;shape=0;error=0;max_row_error=0
    for h in range(p):
        rs=[0]*p
        for x in range(p):
            y=(h-x)%p;rs[(A[x]+B[y]+int(x>h))%p]+=1
        H=rs.count(0);holes+=H;peak=max(peak,max(rs))
        if (a+b)%p==0:
            d=(2*a*h-lin)%p
            if d!=0:
                inv=pow(d,-1,p)
                assert H==min(h+1,p-h-1,inv,p-inv)
            else:assert H==p-(1 if h==p-1 else 2)
        else:
            t=(2*b*h+lin)*pow(2*(a+b),-1,p)%p
            f={sgn*(x-t)%p for x in range(h+1) for sgn in [-1,1]}
            g={sgn*(x-t)%p for x in range(h+1,p) for sgn in [-1,1]}
            e=4*p*H-(2*p-len(f))*(2*p-len(g))
            error+=e;max_row_error=max(max_row_error,abs(e))
            shape+=(2*p-len(f))*(2*p-len(g))
    return dict(a=a,b=b,linear=lin,holes=holes,mixed_peak=peak,shape_numerator=shape,
                total_signed_error_numerator=error,max_row_error_numerator=max_row_error)
for p in (3,5,7,11,17,31,61,127,251,509):
    pairs={(1,p-1,0),(1,p-1,(p-1)//2),(1,1,0),(1,1,p-1),(1,2%p,0),(2%p,1,p//3)}
    if p<12:pairs.update((a,b,k) for a in range(1,p) for b in range(1,p) for k in range(p))
    rows=[run(p,*r) for r in sorted(pairs)]
    print(json.dumps(dict(p=p,cases=len(rows),examples=[r for r in rows if r["a"]==1 and (r["b"],r["linear"]) in [(1,0),(1,p-1),(p-1,0)]],
                          min_opposite=min(r["holes"] for r in rows if (r["a"]+r["b"])%p==0),
                          min_nondegenerate=min(r["holes"] for r in rows if (r["a"]+r["b"])%p!=0),
                          max_nondegenerate=max(r["holes"] for r in rows if (r["a"]+r["b"])%p!=0))),flush=True)
