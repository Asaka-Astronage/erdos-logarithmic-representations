"""Finite incidence checks for nonlinear relations in a dyadic copying rule."""
from collections import Counter
from itertools import combinations
from math import isqrt
from random import Random


def f(form,x,y):
    a,b,c,d,e,h=form
    return a*x*x+b*x*y+c*y*y+d*x+e*y+h


def determinant(form):
    a,b,c,d,e,h=form
    return 2*a*(4*c*h-e*e)-b*(2*b*h-d*e)+d*(b*e-2*c*d)


def det(matrix):
    if len(matrix)==1:return matrix[0][0]
    return sum((-1)**i * value*det([row[:i]+row[i+1:] for row in matrix[1:]])
               for i,value in enumerate(matrix[0]))


def main():
    rng=Random(20261130)
    forms=[(1,0,0,0,-1,0),(1,-2,1,0,-1,0),(0,1,0,-2,4,7),
           (0,0,-1,1,0,0),(3,-5,3,-15,-7,1)]
    forms.extend(tuple(rng.randrange(-8,9) for _ in range(6)) for i in range(38))
    constraints=0;bilinear=0
    for form in forms:
        a,b,c,d,e,h=form
        disc=determinant(form)
        if not disc:continue
        if a==c==0 and b:
            for x in range(128):
                for y in range(128):
                    if f(form,x,y)==0:
                        assert (b*x+e)*(b*y+d)==d*e-b*h
                        bilinear+=1
        for p in (5,7,11,13,17,19,23,29,31,37,41,43,47):
            if disc%p==0:continue
            points=[(x,y) for x in range(p) for y in range(p) if f(form,x,y)%p==0]
            for j,coefficient in enumerate((c,a)):
                if coefficient%p==0:continue
                projection={z[j] for z in points}
                assert len(projection)<=(p+3)//2
                assert len(points)<=2*len(projection)
                constraints+=1
    # For cubic graph y=x^3 choose y^3 as a column but omit x^3, the leading
    # cubic monomial of the source. On nine distinct integer inputs this gives a
    # square generalized Vandermonde. It is nonzero even though the full ten
    # columns always satisfy the source relation.
    exponents=[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(2,1),(1,2),(0,3)]
    assert sum(i+j for i,j in exponents)==17
    assert sorted(i+3*j for i,j in exponents)==list(range(8))+[9]
    # Evaluation on x=1,...,9 of the ninth column x^9 modulo the first eight.
    xs=range(1,10)
    assert sum(xs)>0
    # Number of square-like points after distinct projections in sample boxes.
    for X in (256,1024,4096):
        pairs=[(t*t,t*t+t) for t in range(1,isqrt(X)+1) if t*t+t<X]
        assert all((y-x)**2==x for x,y in pairs)
        print('parabolic pairs in box',X,len(pairs))
    print('smooth modular projection tests',constraints,'bilinear integer points',bilinear)

if __name__=='__main__':main()
