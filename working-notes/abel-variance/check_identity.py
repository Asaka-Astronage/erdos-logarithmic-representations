from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-additive-prefixes/binary-carries/shared-splits"))
# 独立計数の独立検算：(1) [0,N] を「非順序で表示がちょうど1通り」で覆う A⊂[0,N] は無いか（N=5..12）
#                 (2) 恒等式 Λ=1：A⊂N0 の 0/1 で ∫|R_ρ|=F(ρ²)、Σ r ρ^{2n}=F(ρ²)² を N_1(5) の証人で確認
import itertools, math, cmath, sys
def unordered_r(A,n):
    S=set(A); return sum(1 for a in A if a<=n-a and (n-a) in S)
for N in range(5,13):
    cnt=0
    for mask in range(1<<(N+1)):
        A=[i for i in range(N+1) if mask>>i&1]
        if all(unordered_r(A,n)==1 for n in range(N+1)): cnt+=1
    print('N=',N,'一意に覆う集合の数',cnt)
import bases as ek
A=ek.N1_WITNESS[5][1]
A=sorted(A); rho=0.9; M=4096
F=lambda z: sum(z**a for a in A)
lhs=sum(abs(F(rho*cmath.exp(2j*math.pi*k/M))**2) for k in range(M))/M
R={}
for a in A:
    for b in A: R[a+b]=R.get(a+b,0)+1
denom=math.sqrt(sum(v*rho**(2*n) for n,v in R.items()))
print('Λ (N_1(5) の証人, ρ=0.9) =', lhs/denom, ' F(ρ²)=',F(rho**2))
