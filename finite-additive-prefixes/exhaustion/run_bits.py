"""Run disjoint bitsearch shards and combine their cardinality counts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from time import monotonic

from verify import verify_set


def run(k, seconds, jobs, path):
    def search(shard):
        cmd = ["./bitsearch-shard", str(k), str(seconds), str(jobs), str(shard)]
        record = json.loads(subprocess.check_output(cmd, text=True))
        (path / f"shard-{shard:03}.json").write_text(json.dumps(record) + "\n")
        return record

    path.mkdir(exist_ok=True)
    start = monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        records = list(pool.map(search, range(jobs)))
    best = max(row["best_N"] for row in records)
    degree = max(row["max_degree"] for row in records)
    length = max(row["max_cardinality"] for row in records)
    levels = [sum(row["levels"][i] for row in records if i < len(row["levels"]))
              for i in range(length+1)]
    sets = [a for row in records if row["best_N"] == best for a in row["sets"]]
    longest = [a for row in records if row["max_cardinality"] == length
               for a in row["longest_sets"]]
    for a in sets:
        verify_set(a, k, best, 0, "global")
    for a in longest:
        verify_set(a, k, a[-1], 0, "global")
    assert sum(levels) == sum(row["nodes"] for row in records)
    statuses = {row["status"] for row in records}
    status = "witness" if "witness" in statuses else "timeout" if "timeout" in statuses else "exhausted"
    print(json.dumps(dict(k=k, mode="global", n0=0, limit=records[0]["limit"], status=status,
                          seconds=monotonic()-start, jobs=jobs, nodes=sum(levels),
                          best_N=best, max_degree=degree, max_cardinality=length,
                          levels=levels, sets=sets, longest_sets=longest)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, choices=[6, 7])
    parser.add_argument("seconds", type=int)
    parser.add_argument("jobs", type=int)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    if min(args.seconds, args.jobs) < 1:
        parser.error("seconds and jobs must be positive")
    run(args.k, args.seconds, args.jobs, args.directory)
