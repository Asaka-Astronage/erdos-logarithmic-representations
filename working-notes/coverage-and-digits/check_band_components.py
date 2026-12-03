"""Check the interval erosion count and the secondary logarithmic-budget schedule."""
import json
import math

def clipped_union(intervals, left, right):
    kept = []
    for lo, hi in intervals:
        lo, hi = max(lo, left), min(hi, right)
        if hi <= lo:
            continue
        if kept and lo <= kept[-1][1]:
            kept[-1][1] = max(kept[-1][1], hi)
        else:
            kept.append([lo, hi])
    return kept

def schedule(eps, prev, stop):
    left = 16.
    bands = []
    while left < stop:
        width = left**eps * math.log(left**eps) if prev is None else left**(eps/prev[0])
        if prev is None:
            bands.append((left+0.5, left+width-0.5))
        else:
            for a, b in clipped_union(prev[1], 1, min(width, stop-left)):
                if b-a > 1:
                    bands.append((left+a+0.5, left+b-0.5))
        left += width+left**(1-eps)
    return clipped_union(bands, 0, stop)

def length(intervals):
    return sum(b-a for a,b in intervals)

prev = None
for eps in (.75, .55, .4, .31):
    end = 2e7
    bands = schedule(eps, prev, end)
    prev = (eps, bands)
    cuts = clipped_union(bands, end/2, end)
    empty = end/2-length(cuts)
    radius = (end/2)**eps*math.log(end/2)/50
    bad = end/2-sum(max(0,b-a-2*radius) for a,b in cuts)
    assert bad <= empty+2*radius*len(cuts)+1e-4
    print(json.dumps(dict(test="erosion",eps=eps,S=end/2,components=len(cuts),
                          covered=length(cuts),radius=radius,bad=bad,
                          arithmetic_bound=empty+2*radius*len(cuts))))
for power in (2, 3, 5):
    # z=log(u), one step has z increment log(1+1/z+z**power/exp(z)).
    z = 16.
    total = 0.
    for zmax in (32,64,128,256,512):
        while z < zmax:
            width = z**power
            gap_over_u = 1/z
            full_log_step = math.log1p(gap_over_u+width*math.exp(-z))
            if z+full_log_step > zmax:
                break
            total += width
            z += full_log_step
        pred=(z**(power+2)-16**(power+2))/(power+2)
        assert 0.2 < total/pred < 2
        print(json.dumps(dict(test="loglog_outer_width",power=power,log_log_X=z,
                              total_macro_width=total,integral=pred,ratio=total/pred)))
