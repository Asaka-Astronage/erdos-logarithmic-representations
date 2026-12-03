"""Verify cancellation of point-dependent coarse offsets at every earlier dyadic scale."""
import json
for J in (9,13,16):
    for width in (1,2,3):
        for B in (0,1,3):
            w=min(5,J-width-1); n=2**J;peak=0
            for a in range(n):
                z=a
                for k in range(J-1,J-w-1,-1):
                    jumps=(z%7-3)*2**(k-width)+(z*z%3-1)*B
                    if z>=2**k:z=(z-jumps)%2**k
                    q=2**(k-width)
                    dist=min((a-z)%q,(z-a)%q)
                    assert dist<=(J-k)*B
                    peak=max(peak,dist)
            print(json.dumps(dict(J=J,r=width,B=B,depth=w,points=n,largest_remainder=peak)))
