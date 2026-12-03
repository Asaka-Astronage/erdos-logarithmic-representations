"""Test the K=1 sharp bounds, the equality classification, and the rank law."""
import argparse
import json
import subprocess
from pathlib import Path
from adversarial import cap_update

E=Path('evidence')


def first_hole(mask):
    return (mask ^ (mask+1)).bit_length()-1


def integers(mask):
    a=[]
    while mask:
        point=mask&-mask
        a.append(point.bit_length()-1)
        mask-=point
    return tuple(a)


def tile_pairs(g,h):
    D=g*h
    tiles=set()
    def visit(a,b,c):
        t=first_hole(c)
        if t==D:
            if a.bit_count()==g and b.bit_count()==h:
                tiles.add((integers(a),integers(b)))
            return
        if a.bit_count()<g and t+b.bit_length()<=D and not (c & (b<<t)):
            visit(a|(1<<t),b,c|(b<<t))
        if b.bit_count()<h and t+a.bit_length()<=D and not (c & (a<<t)):
            visit(a,b|(1<<t),c|(a<<t))
    visit(1,1,1)
    return tiles


def full_audit(g,h):
    D=g*h
    proposed=set()
    for p,q in tile_pairs(g,h):
        for X,Y in (((0,1,4),(0,2)),((0,2),(0,1,4))):
            proposed.add((tuple(i*D+j for i in X for j in p),
                          tuple(i*D+j for i in Y for j in q)))
    found=set()
    maximum=nodes=0
    def visit(a,b,c,u,v):
        nonlocal maximum,nodes
        nodes+=1
        t=first_hole(c)
        if t>maximum:
            maximum=t
            found.clear()
        if t==maximum:
            found.add((integers(a),integers(b)))
        bit=1<<t
        if not (c&(b<<t)):
            U=cap_update(u,(a|bit)<<t)
            if U: visit(a|bit,b,c|(b<<t),U,v)
        if not (c&(a<<t)):
            V=cap_update(v,(b|bit)<<t)
            if V: visit(a,b|bit,c|(a<<t),u,V)
    visit(1,1,1,(1,)+(0,)*(g-1),(1,)+(0,)*(h-1))
    assert maximum==5*D and found==proposed, (g,h,maximum,len(found),len(proposed))
    return dict(g=g,h=h,length=maximum,oriented_extrema=len(found),nodes=nodes)


def rank_audit(d):
    best=nodes=0
    def visit(a,b,c,X,Y):
        nonlocal best,nodes
        nodes+=1
        if any(abs(i-j)>d for i,j in zip(X,Y)):
            return
        t=first_hole(c)
        if (len(X)>len(Y) and X[len(Y)]+d<t) or (len(Y)>len(X) and Y[len(X)]+d<t):
            return
        if len(X)==len(Y):
            best=max(best,t)
        if not c&(b<<t):
            visit(a|(1<<t),b,c|(b<<t),(*X,t),Y)
        if not c&(a<<t):
            visit(a,b|(1<<t),c|(a<<t),X,(*Y,t))
    visit(1,1,1,(0,),(0,))
    # Independent dense-integer tree. The size bound 2d+1 for equal-size
    # co-Sidon pairs makes g=2d+1 redundant for closed solutions.
    depth=max(15,6*d+8)
    t=json.loads(subprocess.check_output(['./tree','1',str(2*d+1),str(d),str(depth),'global']))
    assert not t['levels'][-1] and t['best_T']+1==best
    assert best<=max(1,4*d)
    return dict(d=d,length=best,first_hole_nodes=nodes,prefix_nodes=sum(t['levels']))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--caps',type=int,default=12)
    p.add_argument('--rank',type=int,default=80)
    args=p.parse_args()
    with (E/'shape_audit.jsonl').open('w',buffering=1) as out:
        for h in range(1,args.caps+1):
            for g in range(1,h+1):
                out.write(json.dumps(full_audit(g,h))+'\n')
    with (E/'rank_audit.jsonl').open('w',buffering=1) as out:
        for d in range(args.rank+1):
            out.write(json.dumps(rank_audit(d))+'\n')
