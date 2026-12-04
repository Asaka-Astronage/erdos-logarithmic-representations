# A⊂[0,N]、全ての m∈[0,2N] で順序つき r_A(m) ≤ K、[1,N]⊂A+A。SAT ⇔ その N が実現可能。
import sys
K=int(sys.argv[1]); N=int(sys.argv[2]); out=sys.argv[3]
nv=0
def new():
    global nv; nv+=1; return nv
x=[new() for _ in range(N+1)]
cl=[]
y={}
for a in range(N+1):
    for b in range(a+1,N+1):
        v=new(); y[a,b]=v
        cl+= [[-v,x[a]],[-v,x[b]],[v,-x[a],-x[b]]]
# 被覆
for n in range(1,N+1):
    c=[]
    for a in range(0,n//2+1):
        b=n-a
        if b>N: continue
        c.append(x[a] if a==b else y[a,b])
    cl.append(c)
# 上限：重み 2（a<b）と 1（a=b）。重複リテラルを許す Sinz の逐次カウンタ。
def atmost(lits,k):
    n=len(lits)
    if n<=k: return
    s=[[new() for j in range(k)] for i in range(n)]
    for i,l in enumerate(lits):
        cl.append([-l,s[i][0]])
        if i>0:
            for j in range(k): cl.append([-s[i-1][j],s[i][j]])
            for j in range(1,k): cl.append([-l,-s[i-1][j-1],s[i][j]])
            cl.append([-l,-s[i-1][k-1]])
for m in range(0,2*N+1):
    lits=[]
    for a in range(0,m//2+1):
        b=m-a
        if b>N: continue
        if a==b: lits.append(x[a])
        else: lits+= [y[a,b],y[a,b]]
    atmost(lits,K)
with open(out,'w') as f:
    f.write(f"p cnf {nv} {len(cl)}\n")
    for c in cl: f.write(" ".join(map(str,c))+" 0\n")
print(out, nv, len(cl))
