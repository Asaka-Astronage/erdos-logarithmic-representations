"""Rebuild the four CNFs, count feasible witnesses and verify the compressed LRAT proofs."""
from collections import Counter
from pathlib import Path
import gzip
import hashlib
import json
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
checker = sys.argv[1] if len(sys.argv) > 1 else "lrat-check"
with tempfile.TemporaryDirectory() as directory:
    for row in json.loads((root / "endpoints.json").read_text()):
        cap, end = row["cap"], row["end"]
        points = row["points"]
        assert points == sorted(set(points)) and points[0] == 0 and points[-1] <= end
        counts = Counter(a + b for a in points for b in points)
        assert all(counts[n] for n in range(end + 1)) and max(counts.values()) <= cap
        stem = f"K{cap}_N{end + 1}"
        cnf = Path(directory) / (stem + ".cnf")
        proof = Path(directory) / (stem + ".lrat")
        subprocess.run([sys.executable, root / "gen.py", str(cap), str(end + 1), cnf], check=True, stdout=subprocess.DEVNULL)
        proof.write_bytes(gzip.decompress((root / (stem + ".lrat.gz")).read_bytes()))
        for path, field in [(cnf, "cnf_sha256"), (proof, "lrat_sha256")]:
            assert hashlib.sha256(path.read_bytes()).hexdigest() == row[field]
        result = subprocess.run([checker, cnf, proof], check=True, capture_output=True)
        assert b"c VERIFIED" in result.stdout.splitlines()
        print(f"cap {cap}: witness through {end}, LRAT verified at {end + 1}")
