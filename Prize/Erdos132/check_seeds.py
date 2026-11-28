"""Build kernel-checked five-edge prefixes in the pinned registry's Lake environment."""

import argparse
from itertools import product
import os
from pathlib import Path
import shutil
import subprocess


PROOFS = Path(__file__).resolve().parents[2]
NAMESPACE = Path("Prize/Erdos132")
NUMERIC_MODULES = ("SevenMasks", "SevenGraph", "SevenSearch", "SevenSeed")


def group_source(a, b):
    lines = [
        "import Mathlib.Tactic.FinCases",
        "import Prize.Erdos132.SevenSeed",
        "",
        "namespace PrizeFormalizations.Erdos132.Seven",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000",
        "set_option cbv.warning false",
        "set_option cbv.maxSteps 25000000",
        "",
    ]
    prefixes = list(product(range(3), repeat=3))
    for c, d, e in prefixes:
        lines += [
            f"private theorem seed{a}{b}{c}{d}{e} : seedCheck (seedCode {a} {b} {c} {d} {e}) = true := by",
            "  decide_cbv",
            "",
        ]
    lines += [
        f"theorem seedGroup{a}{b} : ∀ c d e : Fin 3, seedCheck (seedCode {a} {b} c d e) = true := by",
        "  intro c d e",
        "  fin_cases c <;> fin_cases d <;> fin_cases e",
    ]
    lines.extend(f"  · exact seed{a}{b}{c}{d}{e}" for c, d, e in prefixes)
    lines += ["", "end PrizeFormalizations.Erdos132.Seven", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--group", type=int, choices=range(3), nargs=2, metavar=("A", "B"))
    parser.add_argument("--prechecked", type=Path, help="directory of the nine compiled CI groups")
    args = parser.parse_args()
    output = args.output.resolve()
    folder = output / NAMESPACE
    folder.mkdir(parents=True, exist_ok=True)
    environment = dict(os.environ)
    environment["LEAN_PATH"] = os.pathsep.join(filter(None, [str(output), environment.get("LEAN_PATH")]))

    def compile_module(source_root, name):
        print(f"Checking {name}", flush=True)
        subprocess.run(["lean", "-j", "1", "-R", str(source_root), "-o", str(folder / (name + ".olean")),
                        str(source_root / NAMESPACE / (name + ".lean"))], env=environment, check=True)

    for module in NUMERIC_MODULES:
        if not (folder / (module + ".olean")).exists():
            compile_module(PROOFS, module)
    groups = [args.group] if args.group is not None else product(range(3), repeat=2)
    for a, b in groups:
        module = f"SevenSeed{a}{b}"
        if args.prechecked is None:
            (folder / (module + ".lean")).write_text(group_source(a, b), encoding="utf-8")
            compile_module(output, module)
        else:
            files = list(args.prechecked.glob(module + ".olean*"))
            if not (args.prechecked / (module + ".olean")).is_file():
                raise FileNotFoundError(f"missing compiled certificate {module}")
            for path in files:
                shutil.copyfile(path, folder / path.name)


if __name__ == "__main__":
    main()
