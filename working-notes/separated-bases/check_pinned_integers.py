"""Count the actual integer decompositions of the protected targets in two full rows-of-colors tables."""
from itertools import combinations_with_replacement
from random import Random
from check_pinned_rows import make_rows


def check(m,B,T):
    B=set(B); edges=[[] for _ in range(m)]
    for a,b in combinations_with_replacement(sorted(B),2):
        edges[(a+b)%m].append((a,b))
    private = [e[0] for e in edges if len(e)==1 and 0<e[0][0]<e[0][1]]
    subs=[{a for i,a in enumerate(sorted(B)) if s>>i&1} for s in range(1<<len(B))]
    C=max(subs,key=lambda S:sum((a in S)!=(b in S) for a,b in private))
    D=B-C
    E=[(a,b) if a in C else (b,a) for a,b in private if (a in C)!=(b in C)]
    n0=2*T; sigma=n0%m
    u,v=45*T//(100*m),60*T//(100*m)
    up=(n0-sigma)//m-1-u; vp=420*T//(100*m)-up
    rng=Random(m)
    tables=[]
    for y,s,sign,pivots in ((T,0,1,(u,v)),(4*T,sigma,-1,(up,vp))):
        rows=make_rows(76*y//(100*m)+1,pivots,rng)
        A=set()
        for rowcolor,bases in zip(rows,(C,D)):
            for row in rowcolor:
                l=s+m*row
                if 100*l>=28*y and 100*(l+m)<=76*y:
                    A.update(l+(sign*z)%m for z in bases)
        tables.append(A)
    A0,A1=tables; both=A0|A1
    def pairs(A,n):
        return {(a,n-a) for a in A if 2*a<=n and n-a in A}
    targets=[]
    for a,b in E:
        p,q=m*u+a,m*v+b
        pp,qq=sigma+m*up+(-a)%m,sigma+m*vp+(-b)%m
        assert pairs(both,p+q)=={tuple(sorted((p,q)))}
        assert pairs(both,pp+qq)=={tuple(sorted((pp,qq)))}
        assert p+pp==n0
        targets.append((p+q,pp+qq))
    degree=max(sum(a==x for a,b in E) for x,y in E)
    guarded={n for pair in targets for n in pair}
    pts=sorted(both)
    for i in range(45):
        # Delete from either entire table and insert independent outside points.
        kept={a for a in pts if rng.randrange(4)>0}
        extra={n-rng.choice(pts) for n in guarded if rng.randrange(3)==0}-both
        extra.discard(0); extra={z for z in extra if z>0}
        final=kept|extra
        rescued=sum(any(n-z in final for z in extra) for n in guarded)
        holes=sum(not pairs(final,n) for n in guarded)
        assert holes+rescued+degree*len(pairs(final,n0))>=len(E)
    print('m, physical points in two tables, protected integer targets, matches at specified sum, deletion/insertion checks',m,len(A0),len(A1),len(guarded),len(pairs(both,n0)),45)


if __name__=='__main__':
    check(9,[0,1,3,4],16**4)
    check(25,[0,1,3,5,6,8,14,18],16**4)
