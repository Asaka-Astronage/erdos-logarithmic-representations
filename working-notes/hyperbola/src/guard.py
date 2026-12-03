"""Run one child at a time per worker. Pause at high one-minute load; all files local."""
import os
import signal
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

def run(args, seconds=600, **kw):
    started = time.monotonic()
    while os.getloadavg()[0] > 18:
        if time.monotonic()-started > seconds:
            return None
        time.sleep(1)
    proc = subprocess.Popen(args, start_new_session=True, cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, **kw)
    stopped = False
    try:
        while True:
            if time.monotonic()-started > seconds:
                return None
            try:
                return proc.communicate(timeout=0.5)[0]
            except subprocess.TimeoutExpired:
                high = os.getloadavg()[0] > 18
                if high != stopped and proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGSTOP if high else signal.SIGCONT)
                    stopped = high
    finally:
        if proc.poll() is None:
            os.killpg(proc.pid, signal.SIGKILL)
        proc.wait()
