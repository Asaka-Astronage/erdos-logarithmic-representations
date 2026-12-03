"""N(R) の SAT 符号化（主任、12/02 16:5x）。x_i (i=0..N) = [i∈A]。全 n≤N で 1 ≤ r(n) ≤ R（順序付き r = 2·#{i<n-i: x_i x_{n-i}} + x_{n/2}）。
使い方: python enc.py R N > f.cnf  （SAT なら [0,N] を覆う証人がある＝N(R) ≥ N）。"""
import sys
R, N = int(sys.argv[1]), int(sys.argv[2])
nv = N + 1                      # 変数 1..N+1 が x_0..x_N
cls = []
def new():
    global nv; nv += 1; return nv
X = lambda i: i + 1
cls.append([X(0)])
for n in range(N + 1):
    ys = []
    for i in range(0, (n + 1) // 2):
        j = n - i
        if i == j: continue
        y = new(); ys.append(y)
        cls += [[-y, X(i)], [-y, X(j)], [y, -X(i), -X(j)]]
    s = X(n // 2) if n % 2 == 0 else None
    cls.append(ys + ([s] if s else []))          # r(n) ≥ 1
    # 上限: Σy ≤ R//2、さらに s=1 なら Σy ≤ (R-1)//2
    k1 = R // 2
    k2 = (R - 1) // 2
    m = len(ys)
    if m > k2:
        # 逐次カウンタ: c[i][t] = 先頭 i+1 個の y のうち t+1 個以上が真
        K = k1 + 1
        c = [[new() for _ in range(K)] for _ in range(m)]
        for i in range(m):
            cls.append([-ys[i], c[i][0]])
            if i > 0:
                for t in range(K):
                    cls.append([-c[i-1][t], c[i][t]])
                    if t > 0: cls.append([-ys[i], -c[i-1][t-1], c[i][t]])
        last = c[m-1]
        if m > k1: cls.append([-last[k1]])                 # Σy ≤ k1
        if s is not None and k2 < k1 and m > k2: cls.append([-s, -last[k2]])
        elif s is not None and k2 < k1: pass
print(f"p cnf {nv} {len(cls)}")
print("\n".join(" ".join(map(str, c)) + " 0" for c in cls))
