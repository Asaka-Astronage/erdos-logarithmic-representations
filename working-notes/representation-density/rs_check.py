"""Integer check of the ternary Rudin--Shapiro complementary polynomials."""
from collections import Counter

def digits_phase(n):
    result=0
    while n>=3:
        result+=(n%3)*((n//3)%3)
        n//=3
    return result%3

for m in range(1,7):
    length=3**m
    base=[digits_phase(n) for n in range(length)]
    blocks=[[(v+k*(n//(length//3)))%3 for n,v in enumerate(base)] for k in range(3)]
    for h in range(1,length):
        c=Counter((z[j+h]-z[j])%3 for z in blocks for j in range(length-h))
        assert c[0]==c[1]==c[2]    # 1 + omega + omega^2 = 0
    hist=Counter(8 if v==0 else 2 for v in base)
    assert hist[8]+hist[2]==length
    print("PASS complementary triplet",length,"level counts",hist[2],hist[8])
