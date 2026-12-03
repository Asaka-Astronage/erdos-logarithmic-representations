"""Enumerate ordinary anchor sets and the complete trade between protected holes and one representation count."""
from itertools import combinations_with_replacement


def graph(B,m):
    pairs=[[] for _ in range(m)]
    for a,b in combinations_with_replacement(sorted(B),2):
        pairs[(a+b)%m].append((a,b))
    edges=[r[0] for r in pairs if len(r)==1 and 0<r[0][0]<r[0][1]]
    cuts=[{a for j,a in enumerate(sorted(B)) if s>>j&1} for s in range(1<<len(B))]
    C=max(cuts,key=lambda S:sum((a in S)!=(b in S) for a,b in edges))
    return [(a,b) if a in C else (b,a) for a,b in edges if (a in C)!=(b in C)]


def actual(m,E,T):
    N=2*T; s=N%m
    u,v=45*T//(100*m),60*T//(100*m)
    up=(N-s)//m-1-u; vp=420*T//(100*m)-up
    pos={a:m*u+a for a,b in E}|{b:m*v+b for a,b in E}
    neg={a:s+m*up+(-a)%m for a,b in E}|{b:s+m*vp+(-b)%m for a,b in E}
    targets=[layer[a]+layer[b] for layer in (pos,neg) for a,b in E]
    return pos,neg,targets


def check(m,B):
    E=graph(B,m); T=16**4; N=2*T
    pos,neg,targets=actual(m,E,T)
    pts=sorted(set(pos.values())|set(neg.values()))
    bit={a:1<<i for i,a in enumerate(pts)}
    pairs={n:[bit[a]|bit[n-a] for a in pts if a<=n-a and n-a in bit] for n in targets+[N]}
    assert len(set(targets))==2*len(E) and all(len(pairs[t])==1 for t in targets)
    degrees=sorted((sum(z==a for z,b in E) for a in {z for z,w in E}),reverse=True)
    top=len(degrees); exact=[2*len(E)+1]*(top+1)
    witnesses=[None]*(top+1)
    for s in range(1<<len(pts)):
        k=sum((s&p)==p for p in pairs[N]); holes=sum((s&p[0])!=p[0] for n,p in pairs.items() if n!=N)
        if holes<exact[k]:
            exact[k]=holes;witnesses[k]=s
    assert exact==[len(E)-sum(degrees[:k]) for k in range(top+1)]
    for k in range(top+1):
        nxtpos,nxtneg,nxttargets=actual(m,E,T*16)
        nextpts=sorted(set(nxtpos.values())|set(nxtneg.values()))
        assert len(nextpts)==len(pts)
        S={x for i,x in enumerate(pts) if witnesses[k]>>i&1}|{x for i,x in enumerate(nextpts) if witnesses[top-k]>>i&1}
        assert [sum(2*x<n and n-x in S for x in S) for n in (N,16*N)]==[k,top-k]
        assert [sum(not any(n-a in S for a in S) for n in ts) for ts in (targets,nxttargets)]==[exact[k],exact[top-k]]
    print('modulus, actual points, all masks, degrees, exact loss by allowed unordered matches',m,len(pts),1<<len(pts),degrees,exact)


if __name__=='__main__':
    check(9,[0,1,3,4]);check(25,[0,1,3,5,6,8,14,18])
