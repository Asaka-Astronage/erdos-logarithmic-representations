"""Independent exhaustive checks of the reflected pair identity and the simplex lift."""
from collections import Counter
from itertools import product
from integer_model import BinaryField, Stage


def norm_trace(k):
    q = 1 << k
    f = BinaryField(2*k)
    def mul(a,b):
        if not a or not b:
            return 0
        return f.powers[(f.logs[a]+f.logs[b]) % f.m]
    def div(a,b):
        assert b
        return 0 if a == 0 else f.powers[(f.logs[a]-f.logs[b]) % f.m]
    def conjugate(a):
        return 0 if not a else f.powers[(q*f.logs[a]) % f.m]
    def tr(a):
        return a ^ conjugate(a)

    scalars = [a for a in f.powers if tr(a)==0]
    assert len(scalars) == q-1
    classes = tested = largest = 0
    for c,d in product(scalars,repeat=2):
        grouped = Counter()
        for r in f.powers:
            s = tr(r)
            if not s:
                continue
            p = mul(r,conjugate(r))
            third = c ^ mul(d,r)
            norm = mul(c,c) ^ mul(mul(c,d),s) ^ mul(mul(d,d),p)
            assert norm == mul(third,conjugate(third))
            low_pairs = set()
            for h in f.powers:
                b0,b1,b2 = tr(h),tr(div(h,r)),tr(div(h,third))
                if not all((b0,b1,b2)):
                    continue
                assert mul(b2,norm) == mul(c,b0) ^ mul(mul(d,b1),p)
                assert (b0,b1) not in low_pairs
                low_pairs.add((b0,b1))
                grouped[b0,b1,b2] += 1
                tested += 1
        classes += len(grouped)
        largest = max(largest,max(grouped.values(),default=0))
    assert largest <= 2*q
    print(f'q={q} norm_identity_cases={tested} nonempty_classes={classes} '
          f'largest_r_fiber={largest} bound={2*q} candidates_before_low_test={q*q-q}')


def simplex(q, forms):
    """Four linear forms, plus slope. Enumerate all five-part lifts, over a prime field."""
    inv = {a:pow(a,-1,q) for a in range(1,q)}
    lifts = Counter()
    face_labels = [dict() for _ in range(len(forms)+1)]
    for pt in product(range(q),repeat=len(forms)):
        vx = sum(b*t for (a,b),t in zip(forms,pt)) % q
        vy = -sum(a*t for (a,b),t in zip(forms,pt)) % q
        if not vx:
            continue
        for scale in range(1,q):
            x,y = vx*inv[scale] % q, vy*inv[scale] % q
            lifts[x,y] += 1
            vertex = (*pt,scale)
            labels = [(a*x+b*y)%q for a,b in forms]+[y*inv[x]%q]
            for i,label in enumerate(labels):
                face = vertex[:i]+vertex[i+1:]
                old = face_labels[i].setdefault(face,(label,set()))
                assert old[0] == label and (x,y) not in old[1]
                old[1].add((x,y))
    assert len(lifts)==q*(q-1) and set(lifts.values()) == {(q-1)*q**(len(forms)-2)}
    print(f'prime={q} forms={len(forms)} solutions={len(lifts)} '
          f'lifts_each={min(lifts.values())} total={sum(lifts.values())}')


def quadratic_branches(k):
    stage = Stage(k,shared_one=True)
    f, q = stage.field, stage.q
    levels = [f.powers[i] for i in stage.labels()]
    def mul(a,b):
        return f.powers[(f.logs[a]+f.logs[b])%f.m] if a and b else 0
    def div(a,b):
        assert b
        return f.powers[(f.logs[a]-f.logs[b])%f.m] if a else 0
    def tr(a):
        return a ^ f.powers[(q*f.logs[a])%f.m] if a else 0
    scalars = [a for a in f.powers if tr(a)==0]
    a0,a1,a2 = levels[:3]
    b0,b1,b2 = levels[4:7]
    c0,c1,d0,d2 = levels[8:12]
    K = div(a2,a0)
    D = div(d2 ^ mul(d0,K),c1 ^ mul(c0,div(a1,a0)))
    C = mul(D,div(a1,a0))
    assert D
    hist, loads = Counter(), Counter()
    for u in range(1,f.m):
        if stage.trace(u) is None:
            continue
        y = stage.intersection(u,f.logs[a0],f.logs[c0])
        z = stage.intersection(u,f.logs[a1],f.logs[c1])
        r = f.powers[(z-y)%f.m]
        h = f.powers[stage.intersection(y-z,f.logs[b0],f.logs[b1])]
        S, P = tr(r), mul(r,r^tr(r))
        count = 0
        for b in scalars:
            first = mul(K,b)^C
            left = mul(b2,mul(first,first)^mul(mul(first,D),S)^mul(mul(D,D),P))
            right = mul(b,mul(first,b0)^mul(mul(D,b1),P))
            ratio = div(first^mul(D,r),b)
            actual = tr(div(h,ratio)) == b2
            assert actual == (left==right)
            if actual:
                count += 1
                loads[b] += 1
        assert count <= 2
        hist[count] += 1
    assert max(loads.values()) <= 2*q
    print(f'q={q} quadratic_root_histogram={sorted(hist.items())} '
          f'nonempty_slopes={len(loads)} max_directions_per_slope={max(loads.values())}')


if __name__ == '__main__':
    for k in (2,3,4):
        norm_trace(k)
    for q in (5,7):
        simplex(q,[(1,0),(0,1),(1,1),(2,1)])
    quadratic_branches(6)
