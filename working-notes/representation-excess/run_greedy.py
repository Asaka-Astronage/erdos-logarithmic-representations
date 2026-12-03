"""Run each named experiment as a single-threaded process, at most four at once."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run

LIMIT = 1_000_000
DATA = Path(__file__).resolve().parent / "data"

def configurations():
    for rule in ("original_overlap", "original_peak", "overlap", "peak"):
        yield (rule, 0, 0, 4, 0)
    for divisor, weight in ((4, 4), (8, 12), (16, 32)):
        for rule in ("window", "mix"):
            for seed in (11, 29, 47):
                yield (rule, seed, 128, divisor, weight)

    for ceiling in (8, 10, 11, 12, 13, 14, -1, -2, -3):
        yield ("cap", 0, 0, 4, ceiling)
    for ceiling in (11, 12, 13):
        for seed in (0, 11, 29):
            yield ("cap_all", seed, 0, 4, ceiling)
    for ceiling in (11, 12):
        for seed in (0, 11, 29):
            yield ("reserve", seed, 0, 4, ceiling)
    for weight in (1, 2, 3):
        yield ("soft", 0, 0, 4, weight)
    for divisor, weight in ((8, 12), (16, 32), (32, 64)):
        for seed in (11, 29, 47):
            yield ("roll", seed, 128, divisor, weight)

def label(config):
    rule, seed, _, divisor, weight = config
    if rule in ("cap_all","reserve"):
        return f"{rule}_{weight}_s{seed}"
    if rule == "cap":
        return f"cap_{weight}" if weight>0 else f"cap_log_plus{-weight}"
    if rule == "soft":
        return f"soft_b{2**weight}"
    return rule if seed == 0 else f"{rule}_d{divisor}_w{weight}_s{seed}"

def build(config):
    rule, seed, sample, divisor, weight = config
    name = label(config)
    run([str(DATA.parent/"greedy"), rule, str(LIMIT), str(seed), str(sample),
         str(divisor), str(weight), str(DATA/(name+".tsv"))], check=True)
    print(name, "finished", flush=True)

if __name__ == "__main__":
    DATA.mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=4) as executor:
        list(executor.map(build, configurations()))
