"""Count ordered pairs for each published interval witness, including all sums outside the interval."""
from collections import Counter
import json
from pathlib import Path

for row in json.loads(Path(__file__).with_name("witnesses.json").read_text()):
    points, cap, end = row["points"], row["cap"], row["end"]
    assert points == sorted(set(points)) and points[0] == 0
    counts = Counter(a+b for a in points for b in points)
    assert all(1 <= counts[n] <= cap for n in range(end+1))
    assert max(counts.values()) == row["global_peak"]
    print(cap, end, len(points), max(counts.values()))
