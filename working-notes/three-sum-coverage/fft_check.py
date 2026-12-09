import numpy as np, itertools, sys

rng = np.random.default_rng(20261209)


def counts3(pts, p):
    A = np.zeros((p, p, p))
    for x in set(map(tuple, pts)):
        A[x] = 1
    F = np.fft.fftn(A)
    R = np.rint(np.fft.ifftn(F**3).real).astype(np.int64)
    return R


def counts2(pts, p):
    A = np.zeros((p, p))
    for x in set(map(tuple, pts)):
        A[x] = 1
    F = np.fft.fftn(A)
    return np.rint(np.fft.ifftn(F**2).real).astype(np.int64)


# (1) 二項の行 P1：三放物線 p=101、係数 1,2,35。実測の取り逃しと型ごとの独立予測
p = 101
coefs = [1, 2, 35]
curves = {a: [(x, a * x * x % p) for x in range(p)] for a in coefs}
U = [q for a in coefs for q in curves[a]]
R = counts2(U, p)
miss = (R == 0).mean()
pred = 1.0
for a, b in itertools.combinations_with_replacement(coefs, 2):
    S = np.zeros((p, p), bool)
    for x in curves[a]:
        for y in curves[b]:
            S[(x[0] + y[0]) % p, (x[1] + y[1]) % p] = True
    pred *= 1 - S.mean()
print(f"P1 p=101: miss={miss:.5f} pred_indep={pred:.5f} maxR2={R.max()}")
# (2) S_6 の外部自己同型：PGL(2,5) の P^1(F_5) 上の推移的作用（Sylow を使わない別の作り方）
P1 = [(1, x) for x in range(5)] + [(0, 1)]


def norm(v):
    a, b = v[0] % 5, v[1] % 5
    if a:
        inv = pow(a, -1, 5)
        return (1, b * inv % 5)
    return (0, 1)


H = set()
for a, b, c, d in itertools.product(range(5), repeat=4):
    if (a * d - b * c) % 5:
        H.add(
            tuple(
                P1.index(norm((a * v[0] + b * v[1], c * v[0] + d * v[1]))) for v in P1
            )
        )
assert len(H) == 120


def ctype(g):
    seen = set()
    ct = []
    for i in range(6):
        if i in seen:
            continue
        j = i
        l = 0
        while j not in seen:
            seen.add(j)
            j = g[j]
            l += 1
        ct.append(l)
    return tuple(sorted(ct, reverse=True))


Htypes = {ctype(h) for h in H}
bad = 0
for g in itertools.permutations(range(6)):
    std = any(g[i] == i for i in range(6))
    ex = ctype(g) in Htypes  # g は H の共役に入る ⇔ 剰余類の作用で固定点
    if not (std or ex):
        bad += 1
        bt = ctype(g)
print("S6 types in transitive S5=PGL(2,5):", sorted(Htypes))
print("S6 deranged in both:", bad, "type", bt)
# (3) モーメント曲線の一般の可逆線形像 4 本（独立な乱数種）
for p in [61, 101, 163]:
    pts = []
    for k in range(4):
        while True:
            M = rng.integers(0, p, (3, 3))
            if round(np.linalg.det(M)) % p:
                break
        h = rng.integers(0, p, 3)
        for t in range(p):
            v = np.array([t, t * t % p, t * t * t % p])
            pts.append(tuple((M @ v + h) % p))
    R = counts3(pts, p)
    m = (R == 0).sum()
    print(
        f"4 linear images p={p}: |G|={len(set(pts))} miss={m} frac={m / p**3:.3e} maxR3={R.max()}"
    )
    sys.stdout.flush()
