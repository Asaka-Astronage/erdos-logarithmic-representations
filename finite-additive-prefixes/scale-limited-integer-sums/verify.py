"""Check each archived witness against the full-sum cap and scale-limited coverage."""
import json
from pathlib import Path
from restricted_z import verify

for row in json.loads(Path(__file__).with_name("witnesses.json").read_text()):
    verify(row["points"], row["N"], row["K"], row["c"], row["mode"])
    print(row["K"], row["c"], row["mode"], row["N"], len(row["points"]))
