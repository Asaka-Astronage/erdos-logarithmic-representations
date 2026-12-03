#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
python3 -B check.py --reports certificates/*.json.gz
python3 -B scalar_check.py
python3 -B mark_check.py
python3 -B tiling_bound.py
python3 -B eta_bound.py
python3 -B finite_window.py
python3 -B rs_check.py
