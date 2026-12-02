#!/usr/bin/env python3
"""Check the integer witnesses that make the relaxation feasible one step before each endpoint.

For a start M and an end N-1, the set A (containing 0) must satisfy, for every target
1 <= s <= N-1, r_A(s) <= 3, and r_A(s) >= 1 when s >= M. Here r_A(s) counts ordered pairs
(a, b) in A x A with a + b = s, a diagonal pair once. Putting all mass of every local
distribution on the prefix A ∩ [0, s] shares all moments of every order, so the relaxation
is feasible at N-1. Standard library only.
"""

WITNESSES = {
    # M: (last feasible end, witness set)
    4: (15, [0, 2, 4, 5, 11, 12]),
    5: (19, [0, 3, 5, 6, 7, 15, 16, 17]),
    6: (23, [0, 3, 6, 7, 8, 17, 18, 19]),
    7: (23, [0, 3, 6, 7, 8, 17, 18, 19]),
    8: (23, [0, 3, 5, 6, 10, 14, 18, 22]),
    9: (23, [0, 1, 2, 9, 12, 15, 18, 22]),
    10: (24, [0, 5, 6, 8, 10, 17, 19, 20, 21]),
}
K = 3


def r(A, s):
    S = set(A)
    return sum(1 for a in A if a <= s and (s - a) in S)


def main():
    for M, (end, A) in sorted(WITNESSES.items()):
        assert A[0] == 0 and max(A) <= end
        counts = [r(A, s) for s in range(1, end + 1)]
        for s, c in enumerate(counts, 1):
            assert c <= K, (M, s, c)
            assert s < M or c >= 1, (M, s, c)
        print(f"M={M}: witness valid through target {end}")


if __name__ == "__main__":
    main()
