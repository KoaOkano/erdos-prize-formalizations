"""Build independent portions of Zhang's pinned proof with Lake.

The dependency heuristic only schedules work. The final job asks Lake to build
EHP.MainTheorem from the original sources and checks the registered theorem.
"""
import argparse
from pathlib import Path
import re
import subprocess

from verify import LEMNISCATE


SHARDS = 6
ROOT = "EHP.MainTheorem"
IMPORT = re.compile(r"^[ \t]*(?:(?:public|meta|private)[ \t]+)*import[ \t]+"
                    r"(?:all[ \t]+)?(EHP(?:\.[A-Za-z0-9_]+)+)", re.MULTILINE)


def plan(project):
    imports, closure = {}, {}

    def visit(module):
        if module in closure:
            return
        path = project.joinpath(*module.split(".")).with_suffix(".lean")
        imports[module] = set(IMPORT.findall(path.read_text(encoding="utf8")))
        needed = {module}
        for dependency in sorted(imports[module]):
            visit(dependency)
            needed.update(closure[dependency])
        closure[module] = needed

    visit(ROOT)
    # Cut below the few large joins, so the final runner only links the results
    # of separate certificate families and checks the analytic conclusions.
    eligible = {module for module, needed in closure.items() if len(needed) <= 512}
    covered_inputs = {dep for module in eligible for dep in imports[module]}
    frontier = sorted(eligible - covered_inputs, key=lambda m: (-len(closure[m]), m))
    groups = [[] for _ in range(SHARDS)]
    assigned = [set() for _ in range(SHARDS)]
    for module in frontier:
        deps = closure[module]
        def cost(i):
            fresh = len(deps - assigned[i])
            total = len(assigned[i]) + fresh
            return (3 * total + fresh, fresh, i)
        slot = min(range(SHARDS), key=cost)
        groups[slot].append(module)
        assigned[slot].update(deps)
    assert set.union(*assigned) == eligible
    return groups, [len(modules) for modules in assigned], len(closure) - len(eligible)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--shard", type=int, choices=range(SHARDS))
    args = parser.parse_args()
    checkout = args.checkout.resolve()
    head = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()
    if head != LEMNISCATE:
        raise SystemExit("Expected Zhang's source at " + LEMNISCATE)
    project = checkout / "lean"
    groups, sizes, remaining = plan(project)
    print(f"Native EHP modules per build {sizes}. Final dependent modules {remaining}.", flush=True)
    if args.shard is not None:
        targets = ["+" + module + ":olean" for module in groups[args.shard]]
        subprocess.run(["lake", "build", *targets], cwd=project, check=True)


if __name__ == "__main__":
    main()

