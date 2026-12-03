"""Direct enumeration for an adaptive pass of two oppositely shifted color classes."""
from itertools import combinations, product
from random import Random


def separated(points, gap):
    s=sorted(points)
    return all(y-x>gap for x,y in zip(s,s[1:]))


def extend(old,left,right,h,g):
    lo={x+h for x in left}
    hi={y-h for y in right}
    def far(z,other):
        return all(abs(z-w)>g for w in other)
    keep_l={z for z in lo if far(z,old) and far(z,hi)}
    keep_r={z for z in hi if far(z,old) and far(z,lo)}
    return old|keep_l|keep_r,keep_l,keep_r


def check_case(left,right,old,g,horizon):
    assert separated(left,g) and separated(right,g) and separated(old,g)
    bad={(a,b):0 for a,b in product(left,right)}
    for h in range(horizon):
        s,lo,hi=extend(old,left,right,h,g)
        assert separated(s,g)
        for a,b in bad:
            if a+h in lo and b-h in hi:
                assert a+b in {a+h+q for q in hi}
            else:
                bad[a,b]+=1
    bound=(2*g+1)*(2*len(old)+len(left)+len(right))
    assert max(bad.values(),default=0)<=bound
    return max(bad.values(),default=0),bound


def main():
    options=[set(p) for n in range(3) for p in combinations(range(4),n) if separated(p,1)]
    count=0
    for l,r,e in product(options, repeat=3):
        check_case(l,r,e,1,10)
        count+=1
    print("exhaustive_inputs",count)
    rng=Random(259)
    old=set()
    left=set(range(0,900,69))
    right=set(range(20,900,77))
    for j in range(5):
        maxbad,bound=check_case(left,right,old,2,1501)
        h=rng.randrange(1501)
        old,_,_=extend(old,left,right,h,2)
        print("pass",j+1,"maxbad",maxbad,"counting_bound",bound,"population",len(old))
    assert separated(old,2)


if __name__=="__main__":
    main()
