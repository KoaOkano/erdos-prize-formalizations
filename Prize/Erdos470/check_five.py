"""Check the excess-630 support bound with the Lean toolchain in the current environment.

Run this script under `lake env` inside the pinned Formal Conjectures checkout.
Its argument is a writable output directory for the project's compiled modules.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    output = args.output.resolve()
    package = Path("Prize/Erdos470")
    (output / package).mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(output) + os.pathsep + env["LEAN_PATH"]

    def compile_module(name):
        print(f"Checking {name}", flush=True)
        source = root / package / f"{name}.lean"
        target = output / package / f"{name}.olean"
        subprocess.run(["lean", "-j", "1", "-R", str(root), "-o", str(target), str(source)],
                       env=env, check=True)

    for name in ("FiveCertificate", "FiveWindows", "PrimeSieve", "FiveEnumeration",
                 "FiveDivisors", "FiveSupport", "FiveCases", "FiveRanges"):
        compile_module(name)
    parts = sorted(path.stem for path in (root / package).glob("Intervals*.lean"))
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_module, parts))
    compile_module("FivePrimes")
    print("Lean checked the unrestricted six-prime lower bound and its transitive axiom list.")


if __name__ == "__main__":
    main()
