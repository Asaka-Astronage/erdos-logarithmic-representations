"""Regenerate the all-even baseline by greedy insertion and one-point changes."""
def score(points,limit):
    counts = [0]*(limit+1)
    for x in points:
        for y in points:
            if x+y<=limit:
                counts[x+y] += 1
    return counts.count(0),max(counts),len(points)

def construct(limit):
    points = {0}
    while True:
        missing,peak,size = score(points,limit)
        if missing==0:
            break
        options = []
        for x in range(limit+1):
            if x not in points:
                nmissing,npeak,_ = score(points|{x},limit)
                options.append(((nmissing>0,npeak,nmissing,x),x))
        points.add(min(options)[1])
    while True:
        best = (peak,size)
        next_points = points
        def consider(candidate):
            nonlocal best,next_points
            missing,peak,size = score(candidate,limit)
            if missing==0 and (peak,size)<best:
                best = peak,size
                next_points = candidate
        for x in sorted(points-{0}):
            consider(points-{x})
        for y in sorted(set(range(limit+1))-points):
            consider(points|{y})
        for x in sorted(points-{0}):
            for y in sorted(set(range(limit+1))-points):
                consider((points-{x})|{y})
        if next_points is points:
            return sorted(2*x for x in points)
        points = next_points
        peak,size = best

if __name__=='__main__':
    import json
    from pathlib import Path
    from check import inspect
    rows = json.loads(Path(__file__).with_name('witnesses.json').read_text())
    for row in rows:
        if all(x%2==0 for x in row['A']):
            points = construct(row['N']//2)
            assert points==row['A']
            print(row['N'],inspect(row['N'],row['cap'],points))
