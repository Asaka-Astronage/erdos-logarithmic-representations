"""Measure a fixed digit basis and a fixed square-mean-bounded basis on N_0."""
from math import isqrt, sqrt
from subprocess import run
import numpy as np
from analyze_greedy import MARKS, table
from run_greedy import DATA, LIMIT

def digit_basis(bound):
    side = [0]
    place = 1
    while place <= bound:
        side += [x+place for x in side if x+place <= bound]
        place *= 4
    return sorted(set(side) | {2*x for x in side if 2*x<=bound})

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

def tang_block(p):
    q = p*p
    core = {x+2*p*((k*x*x)%p) for k in (3,4,6) for x in range(p)}
    return {x+t for x in core for t in (0,2*q-p,2*q,2*q+p)}

def block_basis(bound):
    first = 2048
    items = set(digit_basis(first-1))
    length = first
    while length//4 <= bound:
        p = max(v for v in range(13,isqrt(length//8)+1,8) if prime(v))
        q = p*p
        block = tang_block(p)
        for l in range(0,(length+2*q-1)//(2*q)):
            shift = (length-4*q)//2 + l*q
            if shift>bound: break
            items.update(x+shift for x in block if x+shift<=bound)
        length *= 2
    return sorted(a for a in items if a<=bound)

def reps(items,bound):
    payload = ("\n".join(map(str,[bound,*items]))+"\n").encode()
    raw = run([str(DATA.parent/"square_counts")],input=payload,capture_output=True,check=True).stdout
    ordered = np.frombuffer(raw,dtype=np.int32)
    assert len(ordered)==bound+1 and 0<=ordered.min() and ordered.max()<=len(items)
    r = ordered.copy()
    a = np.asarray(items)
    r[2*a[a<=bound//2]] += 1
    assert np.all(r%2==0)
    return r//2

def main():
    rows=[]
    for name,build in (("digits",digit_basis),("ruzsa_tang",block_basis)):
        bound=2*LIMIT
        items=build(bound)
        r=reps(items,bound)
        assert r.min()>=1
        a=np.array(items)
        support=np.zeros(bound+1,dtype=bool)
        support[a]=True
        for n in (23,9999,123451,456789,LIMIT,2*LIMIT):
            left=a[a<=n//2]
            assert int(support[n-left].sum())==r[n]
        for n in sorted(set(MARKS+[4**k-1 for k in range(3,11) if 4**k-1<=LIMIT])):
            m=int(np.searchsorted(a,n,side="right"))
            prefix=r[:n+1].astype(np.int64)
            window=prefix[n//2+1:]
            rows.append(dict(model=name,N=n,m=m,W0=m/sqrt(2*n),W_pos=(m-1)/sqrt(2*n),max_N=int(prefix.max()),
                max_2N=int(r[:2*n+1].max()),mean=float(prefix.mean()),
                mean_square=float(np.mean(prefix*prefix)),repeated=int(np.count_nonzero(prefix>1)),
                duplicate_share=1-(n+1)/int(prefix.sum()),
                window_duplicate_share=1-len(window)/int(window.sum())))
    table("controls.tsv",rows)
    blocks=[]
    for p in (13,29,61,149,317):
        block=sorted(tang_block(p))
        q=p*p
        r=reps(block,2*max(block))
        on_interval=r[4*q:6*q].astype(np.int64)
        ordered=2*r
        ordered[2*np.array(block)]-=1
        assert on_interval.min()>=1 and ordered.max()<=256 and len(block)<=12*p
        blocks.append(dict(p=p,m=len(block),start=4*q,end_exclusive=6*q,
                           min_r=int(on_interval.min()),max_r=int(on_interval.max()),
                           mean_r2=float(np.mean(on_interval**2)),
                           global_max_ordered=int(ordered.max())))
    table("tang_blocks.tsv",blocks)
    for row in rows:
        if row["N"] in (10000,100000,1000000): print(row)

if __name__=="__main__":
    main()
