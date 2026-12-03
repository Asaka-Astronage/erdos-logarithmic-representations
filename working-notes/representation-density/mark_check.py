"""Exact common-sum factorial moments and the finite sign test under split independence."""
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial

def falling(n,k):
    return factorial(n)//factorial(n-k) if k<=n else 0

def check():
    moments=[F(2*falling(1,k)+falling(4,k),3) for k in range(5)]
    assert moments==[1,2,4,8,8]
    for j in range(10):
        q=(j-1)*(j-4)
        assert q*q==falling(j,4)-4*falling(j,3)+10*falling(j,2)-16*j+16
    # Replacing factorial powers by lambda^k gives the Poisson expectation.
    for v in (F(-1),F(0),F(1,2),F(3,2),F(2)):
        assert v**4-4*v**3+10*v*v-16*v+16==6+(v-1)**4+4*(v-F(3,2))**2
    for n in range(81):
        norm=sum((-1)**(i+j)*comb(n,i)*comb(n,j)*comb(i+j,i)
                 for i in range(n+1) for j in range(n+1))
        assert norm==1
    s=F(0)
    for split_index in range(100):
        s+=F(comb(2*split_index,split_index),4**split_index)**2
        if s>2:break
    assert s-s*s/2<0
    # Check the difference-intersection identity including every diagonal term.
    A={0,1,3,5,7,8,10,15,17,21,29,32}
    r=Counter(a+b for a in A for b in A)
    collisions=Counter()
    for h in range(1,max(A)+1):
        common=[x for x in A if x+h in A]
        for x in common:
            for y in common:
                if x!=y:collisions[x+y+h]+=1
    for n in range(2*max(A)+5):
        diagonal=int(n%2==0 and n//2 in A)
        u=(r[n]-diagonal)//2
        assert 2*(u-1)*(u-4)==collisions[n]-4*r[n]+8+(5-r[n])*diagonal
    print("PASS exact difference-intersection identity, including diagonal exceptions.")
    print("PASS endpoint factorial moments 1,2,4,8,8; Poisson fourth 16.")
    print("PASS Laguerre norms 0..80; independent splits at C=3/2 violate H0",
          f"for indices 0..{split_index}, degree {2*split_index}.")
if __name__=='__main__':check()
