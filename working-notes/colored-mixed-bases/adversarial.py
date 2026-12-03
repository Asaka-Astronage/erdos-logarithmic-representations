"""Look for violations of the proposed K=1 bound without using a digit decomposition."""
import argparse
import json
import time
from pathlib import Path


class Deadline(Exception):
    pass


def cap_update(old, added):
    if old[-1] & added:
        return None
    return (old[0] | added, *(b | (a & added) for a,b in zip(old,old[1:])))


def unique_tree(g,h,deadline):
    # Both colors start with 0. At any state the first missing sum is the
    # only possible next occupied point. An earlier one would duplicate a sum.
    nodes = best = same = 0
    exemplar = None
    exact_rank = {}
    ratio_fail = 0
    def walk(A,B,C,U,V):
        nonlocal nodes,best,same,exemplar,ratio_fail
        nodes+=1
        if nodes%2048==0 and time.monotonic()>=deadline:
            raise Deadline
        gap=(C ^ (C+1)).bit_length()-1
        if gap>best:
            best=gap
            exemplar=(A,B)
        if A.bit_count()==B.bit_count():
            same=max(same,gap)
            if gap and A.bit_count()>1:
                a,b=A,B
                d=0
                while a:
                    x,y=a & -a,b & -b
                    d=max(d,abs(x.bit_length()-y.bit_length()))
                    a-=x
                    b-=y
                exact_rank[d]=max(exact_rank.get(d,0),gap)
                if gap>4*d:
                    ratio_fail+=1
        bit=1<<gap
        if not ((B<<gap)&C):
            newA=A|bit
            u=cap_update(U,newA<<gap)
            if u is not None:
                walk(newA,B,C|(B<<gap),u,V)
        if not ((A<<gap)&C):
            newB=B|bit
            v=cap_update(V,newB<<gap)
            if v is not None:
                walk(A,newB,C|(A<<gap),U,v)
    try:
        walk(1,1,1,(1,)+(0,)*(g-1),(1,)+(0,)*(h-1))
        complete=True
    except Deadline:
        complete=False
    # In a complete finite positive case best and same are interval lengths.
    if complete:
        assert best==5*g*h, (g,h,best,exemplar)
        if g==h:
            assert same==4*g*g, (g,same)
    return dict(g=g,h=h,complete=complete,nodes=nodes,longest=best,equal=same,
                exceeds_four_d=ratio_fail)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--seconds',type=int,default=45)
    p.add_argument('--max-cap',type=int,default=64)
    p.add_argument('--output',type=Path,default=Path('evidence/adversarial.jsonl'))
    a=p.parse_args()
    end=time.monotonic()+a.seconds
    with a.output.open('w',buffering=1) as f:
        for g,h in sorted(((g,h) for h in range(1,a.max_cap+1) for g in range(1,h+1)),key=lambda x:(sum(x),x[1])):
            row=unique_tree(g,h,end)
            f.write(json.dumps(row)+'\n')
            if not row['complete'] or time.monotonic()>=end:
                break
