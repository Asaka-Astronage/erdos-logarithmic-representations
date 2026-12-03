# 有限計算: 貪欲に作った「薄い基底」(0∈A, 全 n≤N を被覆, 順序つき r≤K を目標) で、
# 各 n の表現 a+b=n について「2進加算の最長の桁上がり連なり」の最小値 L(n) と |S(n)|（1の桁数）を比べる。
# NS の壁: L(n) が |S(n)| の関数で抑えられない n がどれだけあるか。
import random, sys
def carry_run(a,b):
    c=0; run=0; best=0
    while a or b or c:
        s=(a&1)+(b&1)+c
        c = 1 if s>=2 else 0
        run = run+1 if c else 0
        best=max(best,run); a>>=1; b>>=1
    return best
def build(N, seed):
    rnd=random.Random(seed)
    A=[0]; inA=bytearray(N+1); inA[0]=1
    r=[0]*(2*N+2); r[0]=1
    for n in range(1,N+1):
        if r[n]==0:
            # 未被覆: n を覆う新点 x を候補から選ぶ（x と n-x の一方が A）。r の最大増分が最小のものをランダムに
            cands=[a for a in A if a<=n and not inA[n-a]] or [n]
            best=None
            for a in rnd.sample(cands,min(40,len(cands))):
                x=n-a
                inc=max([r[x+b]+ (2 if x!=b else 1) for b in A]+[r[2*x]+1])
                if best is None or inc<best[0]: best=(inc,x)
            x=best[1]
            for b in A:
                r[x+b]+= 2 if x!=b else 1
            r[2*x]+=1; A.append(x); inA[x]=1
    return sorted(A), r
N=int(sys.argv[1]) if len(sys.argv)>1 else 4096
A,r=build(N,1)
S=set(A)
print("N",N,"|A|",len(A),"max r",max(r[:N+1]))
from collections import defaultdict
tab=defaultdict(list)
for n in range(1,N+1):
    L=min(carry_run(a,n-a) for a in A if a<=n and (n-a) in S)
    tab[bin(n).count('1')].append(L)
print("|S(n)|  件数  L(n)の最大  平均  L>|S|の割合")
for k in sorted(tab):
    v=tab[k]; print(k,len(v),max(v),round(sum(v)/len(v),2),round(sum(1 for x in v if x>k)/len(v),3))
