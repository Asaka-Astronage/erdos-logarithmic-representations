"""Direct small models for the interval kernel and wide repair endpoints."""
from math import sqrt


def main():
    mass = [0.0]
    c = 2.4
    for a in range(1, 701):
        mass.append(mass[-1] + min(1, c/sqrt(a)))
    w = 31/32
    checked = hits = 0
    for h in range(64, 257):
        lo = (h+63)//64
        hi = h-lo
        length = hi-lo+1
        assert w*h-1 <= length <= w*h+1
        for n in range(0, 621):
            a = max(1, n-hi)
            b = n-lo
            total = mass[b]-mass[a-1] if b>=a else 0
            s = n/h
            f = sqrt(max(0,s-1/64))-sqrt(max(0,s-63/64))
            assert total <= 2*c*sqrt(h)*f+2*c+1e-10
            # Independently count the two endpoints with their respective partners in an integer mask.
            if n%19==0:
                core={j for j in range(max(0,n-hi),max(0,n-lo+1)) if j%7 in (0,3,5)}
                actual=sum((n-u in core)+(n-h+u in core) for u in range(lo,hi+1))
                assert actual==2*sum(v in core for v in range(n-hi,n-lo+1))
                hits+=1
            checked+=1
    print('Intervals checked directly:',checked,'two-endpoint counts:',hits)


if __name__=='__main__': main()
