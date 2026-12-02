"""整数の陽性対照: 0∈A⊆[0,N]、全 s≤N で r(s)≤K、M≤s≤N で r(s)≥1 を満たす A がある最大の N を探す。

r(s) は順序付き（(i,j) と (j,i) を別に数える）。第2〜15回の GE5 と同じ規約。
整数解があればその端までは緩和も可行なので、緩和の「初不可端」の下界（＋1）になる。
2026-12-02（長時間掃引の最初の例）。
"""
import sys
import time


def int_end(K, M, nmax, node_cap=50_000_000, deadline=None):
    """(最大の端, その証人の集合, 打ち切ったか) を返す。端が nmax に届いたら止める。"""
    best = (0, [0])
    elems = [0]          # A の元（昇順）
    inA = bytearray(nmax + 2)
    inA[0] = 1
    nodes = 0
    cut = False

    def r_without(n):
        # 0<i<n の i∈A で n-i∈A の個数（順序付き）。n 自身は含めない。
        c = 0
        for i in elems:
            if 0 < i < n and inA[n - i]:
                c += 1
        return c

    # 反復 DFS: 各深さ n で x_n ∈ {1,0} を試す
    stack = [(1, 0)]     # (n, 次に試す選択肢の番号)
    choices = (1, 0)
    while stack:
        n, k = stack[-1]
        if k >= 2:
            stack.pop()
            if stack:
                m = stack[-1][0]
                if inA[m]:
                    inA[m] = 0
                    elems.pop()
            continue
        stack[-1] = (n, k + 1)
        b = choices[k]
        nodes += 1
        if nodes > node_cap or (deadline and nodes % 100000 == 0 and time.time() > deadline):
            cut = True
            break
        r = r_without(n) + 2 * b
        if r > K or (n >= M and r < 1):
            continue
        if b:
            inA[n] = 1
            elems.append(n)
        if n > best[0]:
            best = (n, list(elems))
            if n >= nmax:
                break
        stack.append((n + 1, 0))
        # 子の探索が終わったら親の位置で元を外す（上の pop 処理）
    return best[0], best[1], cut


if __name__ == "__main__":
    K, nmax = int(sys.argv[1]), int(sys.argv[2])
    for M in map(int, sys.argv[3:]):
        t = time.time()
        e, w, cut = int_end(K, M, nmax)
        print(M, e, w, "cut" if cut else "", f"{time.time()-t:.1f}s", flush=True)
