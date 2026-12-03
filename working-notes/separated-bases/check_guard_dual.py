"""All choices of sacrificed private targets, with an explicit one-row LP dual."""
from check_guard_frontier import graph


def check(B,m):
    E=graph(B,m);n=len(E);C=sorted({z for z,w in E})
    weights=[(1+(z+3*w)%7,1+(2*z+w)%5) for z,w in E]
    S=sorted((min(sum(weights[j][0] for j,e in enumerate(E) if e[0]==z),
                      sum(weights[j][1] for j,e in enumerate(E) if e[0]==z)) for z in C),reverse=True)
    caps=[k/2 for k in range(2*len(C)+1)]
    target=[sum(S[int(k):])-(k-int(k))*(S[int(k)] if k<len(S) else 0) for k in caps]
    opt=[float('inf')]*len(caps)
    for paid in range(1<<(2*n)):
        cost=0;loads={z:[0,0] for z in C}
        for i,(z,w) in enumerate(E):
            for side in (0,1):
                wt=weights[i][side]
                if paid>>(i+side*n)&1:cost+=wt
                else:loads[z][side]+=wt
        a=sorted((min(row) for row in loads.values()),reverse=True)
        for j,k in enumerate(caps):
            lam=S[int(k)] if k<len(S) else 0
            bound=cost+sum(min(x,lam) for x in a)-k*lam
            exact=cost+sum(a[int(k):])-(k-int(k))*(a[int(k)] if k<len(a) else 0)
            assert bound>=target[j] and exact>=bound
            opt[j]=min(opt[j],exact)
    assert opt==target
    print('m, total designations, weighted common loads, optimum at half-integer caps',m,1<<(2*n),S,target)


if __name__=='__main__':
    check([0,1,3,4],9);check([0,1,3,5,6,8,14,18],25)
