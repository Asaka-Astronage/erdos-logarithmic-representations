"""A genuine finite square with representation levels 2,2,8 on a long window."""
from collections import Counter
from fractions import Fraction

def window(p,q):
    assert p>=4 and q%3==0
    B=p*q
    # Each progression of a given residue modulo q is sampled 1 or 4 times
    # in every p consecutive positions along that progression.
    A=set(q*j for j in range(p))
    for i in range(3*B,6*B):
        if (i//q)%p < (4 if i%3==0 else 1):
            A.add(i)
    rep=Counter(i+j for i in A for j in A)
    vals=[rep[i] for i in range(4*B,6*B)]
    for n,r in enumerate(vals,4*B):
        assert r==(8 if n%3==0 else 2)
    mean=Fraction(sum(vals),len(vals))
    C=sum((v-mean)**2 for v in vals)/len(vals)/mean
    assert C==2 and mean==4
    print(f"p={p}, q={q}, |A|={len(A)}, window=[{4*B},{6*B-1}], hist={dict(Counter(vals))}, mean={mean}, Var/mean={C}")

if __name__=="__main__":
    for p,q in [(12,12),(37,39),(97,99)]: window(p,q)
