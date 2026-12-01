"""Verify the finite sums by counting ordered pairs with integer arithmetic."""

import json
from pathlib import Path


def verify(record):
    cap, end, points = (record[key] for key in ("R", "N", "A"))
    if not points or points[0] != 0 or points != sorted(set(points)):
        raise ValueError(f"R={cap}: the point list must be increasing and start at zero")
    if any(type(point) is not int for point in points):
        raise ValueError(f"R={cap}: all points must be integers")

    counts = [0] * (2 * points[-1] + 2)
    for first in points:
        for second in points:
            counts[first + second] += 1

    if not 0 <= end < len(counts) - 1:
        raise ValueError(f"R={cap}: invalid interval endpoint")
    if min(counts[: end + 1]) < 1 or max(counts) > cap or counts[end + 1] != 0:
        raise ValueError(f"R={cap}: coverage, multiplicity cap, or first missing sum failed")
    print(f"R={cap} N={end} |A|={len(points)} max(A)={points[-1]} "
          f"max(r_A)={max(counts)} r_A(N+1)=0")


if __name__ == "__main__":
    source = Path(__file__).with_name("witnesses.json")
    for data in json.loads(source.read_text(encoding="utf-8")):
        verify(data)
