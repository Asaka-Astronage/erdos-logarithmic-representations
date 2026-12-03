N=20
best=None; res=[]
for m in range(1<<(N+1)):
    if not (m&1 and m&2): continue
    A=[i for i in range(N+1) if m>>i&1]
    r=[0]*(N+1); ok=True
    for a in A:
        for b in A:
            if a+b<=N: r[a+b]+=1
    if 0 in r: continue
    mx=max(r)
    key=(mx,len(A))
    if best is None or key<best: best=key; res=[(A,r)]
    elif key==best: res.append((A,r))
print("best (max r, |A|):",best,"count",len(res))
for A,r in res[:12]: print(A, r)
# also: smallest max r regardless of size, report min size for each max
import collections
