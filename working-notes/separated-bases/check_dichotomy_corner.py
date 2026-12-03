"""Check the top four-point corner in proper finite cubes, without a superincreasing assumption."""
from itertools import combinations
from fractions import Fraction

for t,limit in ((3,19),(4,20),(5,20),(6,24)):
    count=0;worst=Fraction(0)
    tests=list(combinations(range(1,limit+1),t)) if t<=5 else []
    tests += [tuple((1<<i)+j*(3**i) for i in range(t)) for j in range(1,21)]
    for d in tests:
        sums={0}
        for v in d:
            shifted={s+v for s in sums}
            if not sums.isdisjoint(shifted):break
            sums|=shifted
        else:
            y=sum(d[2:]);a,b=d[:2];q={y,y+a,y+b,y+a+b}
            assert len(q)==4 and q<=sums and y+(y+a+b)==(y+a)+(y+b)
            assert (a+b)*(t-2)<=2*y
            worst=max(worst,Fraction(a+b,y));count+=1
    print('dimension, proper cubes, largest observed relative corner width, general upper bound',t,count,str(worst),str(Fraction(2,t-2)))
