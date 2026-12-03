"""Run all independent checks using only the Python standard library."""
import importlib.util
from pathlib import Path
from check_budget import fourier, budgets
from check_endpoint import verify as endpoints
from check_gate import verify as gate
from check_cycle import verify as cycles

def main():
    fourier()
    budgets()
    endpoints()
    gate()
    cycles()
    # Reuse the previous independent checker for previously established certificates.
    source=Path(__file__).resolve().parent.parent/'14'/'verify.py'
    spec=importlib.util.spec_from_file_location('round14_check',source)
    previous=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(previous)
    previous.verify_old(2,2)
    previous.verify_old(3,1)
    previous.verify_cyclic14()

if __name__=='__main__':main()
