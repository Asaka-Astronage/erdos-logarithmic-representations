N=20
from collections import Counter
cnt=Counter(); ex=[]; bestu=None; resu=[]
for m in range(1<<(N+1)):
    if not (m&1 and m&2): continue
    A=[i for i in range(N+1) if m>>i&1]
    r=[0]*(N+1); u=[0]*(N+1)
    for i,a in enumerate(A):
        for b in A:
            if a+b<=N: r[a+b]+=1
        for b in A[i:]:
            if a+b<=N: u[a+b]+=1
    if 0 in r: continue
    if max(r)==4: cnt[len(A)]+=1; ex.append(A)
    k=(max(u),len(A))
    if bestu is None or k<bestu: bestu=k; resu=[A]
    elif k==bestu: resu.append(A)
print("max r=4 sets by size:",dict(sorted(cnt.items())))
for A in sorted(ex,key=len)[:8]: print(A,"gaps",[b-a for a,b in zip(A,A[1:])])
print("unordered best (max, |A|):",bestu,len(resu)); 
for A in resu[:6]: print(A,"gaps",[b-a for a,b in zip(A,A[1:])])
