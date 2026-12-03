"""A cyclic full-cover lift with separated occupied rows and Sidon colors."""
from collections import Counter
from itertools import combinations_with_replacement
from random import Random


def rotate(bits, k, length):
    return ((bits << k) | (bits >> (length-k))) & ((1 << length)-1)


def sidon(points):
    sums = Counter(a+b for a,b in combinations_with_replacement(points,2))
    return max(sums.values(),default=0) <= 1


def check(p,B):
    m=p*p
    colors=[]
    for a in B:
        for S in colors:
            if (not S or a-S[-1]>=p) and sidon(S+[a]):
                S.append(a)
                break
        else:
            colors.append([a])
    K = 401*len(colors)+1
    rng=Random(52778)
    for attempt in range(100):
        order=list(range(K))
        rng.shuffle(order)
        busy=set();tags=[set() for _ in colors]
        for h in order:
            if (h-1)%K not in busy and (h+1)%K not in busy:
                busy.add(h)
                rng.choice(tags).add(h)
        if all(len({(a+b)%K for a in T for b in U})==K for T in tags for U in tags):
            break
    else:
        raise ValueError("no complete palette")
    A=sorted(h*m+a for S,T in zip(colors,tags) for h in T for a in S)
    G=K*m
    assert min((A+ [A[0]+G])[i+1]-a for i,a in enumerate(A))>=p
    bits=sum(1<<a for a in A)
    sums=0
    for a in A:sums |= rotate(bits,a,G)
    assert sums==(1<<G)-1
    for h in range(K):
        S=tuple(a%m for a in A if a//m==h)
        assert sidon(S) and (not S or (h+1)%K not in busy)
    print("p,colors,palette,output points,covered cyclic residues,min cyclic gap",
          p,len(colors),K,len(A),G,min(y-x for x,y in zip(A,A[1:]+[A[0]+G])))


if __name__=="__main__":
    check(3,[0,1,3,4])
    check(5,[0,1,3,5,6,8,14,18])
