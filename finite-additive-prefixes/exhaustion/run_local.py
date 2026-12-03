"""Run disjoint local-search shards, pruning against a verified lower bound."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from time import monotonic

from verify import verify_set


def run(k, limit, seconds, jobs, directory, seed, bitset):
    with seed.open() as file:
        witness = json.load(file)
    floor = witness["best_N"]
    if not 0 <= floor < limit:
        raise ValueError("seed endpoint must lie below the search limit")
    verify_set(witness["sets"][0], k, floor, 0, "local")

    def search(shard):
        if bitset:
            binary, args = "./bitsearch-local", [k, seconds, jobs, shard, floor, limit]
        else:
            binary, args = "./search-next", [k, limit, seconds, "local", 0, jobs, shard, floor]
        row = json.loads(subprocess.check_output([binary, *map(str, args)], text=True))
        (directory / f"shard-{shard:03}.json").write_text(json.dumps(row) + "\n")
        return row

    directory.mkdir(exist_ok=True)
    start = monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        rows = list(pool.map(search, range(jobs)))
    best = max(floor, max(row["best_N"] for row in rows))
    sets = {tuple(a) for row in rows if row["best_N"] == best for a in row["sets"]}
    if best == floor:
        sets.update(map(tuple, witness["sets"]))
    for a in sets:
        verify_set(a, k, best, 0, "local")
    statuses = {row["status"] for row in rows}
    status = "witness" if "witness" in statuses else "timeout" if "timeout" in statuses else "exhausted"
    print(json.dumps(dict(k=k, mode="local", n0=0, limit=limit, status=status,
                          seconds=monotonic()-start, jobs=jobs, floor_N=floor, bitset=bitset,
                          nodes=sum(row["nodes"] for row in rows),
                          best_N=best, sets=sorted(sets))))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ("k", "limit", "seconds", "jobs"):
        parser.add_argument(argument, type=int)
    parser.add_argument("directory", type=Path)
    parser.add_argument("seed", type=Path)
    parser.add_argument("--bitset", action="store_true")
    args = parser.parse_args()
    if min(args.seconds, args.jobs) < 1:
        parser.error("seconds and jobs must be positive")
    run(args.k, args.limit, args.seconds, args.jobs, args.directory, args.seed, args.bitset)
