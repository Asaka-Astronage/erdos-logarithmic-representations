"""Recount the signed-position permutations in the proof, for orders 3 to 8."""

from itertools import permutations
from math import comb, factorial


for order in range(3, 9):
    positive_count = order // 2
    positive_values = set(range(positive_count))
    no_internal_match = sum(
        set(ordering[:positive_count]) == positive_values
        for ordering in permutations(range(order))
    )
    expected_excluded = factorial(positive_count) * factorial(order - positive_count)
    assert no_internal_match == expected_excluded
    assert 3 * (comb(order, positive_count) - 1) >= 2 * comb(order, positive_count)
    print(order, factorial(order) - no_internal_match, 4 * factorial(order))
