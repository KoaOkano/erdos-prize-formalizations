"""Enumerate three-colour graphs using the Gram rules certified in SevenTables.lean."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import re


def read_table(name):
    source = Path(__file__).with_name("SevenMasks.lean").read_text(encoding="utf-8")
    match = re.search(rf"def {name} : Array ℕ :=\s*#\[(.*?)\]", source, re.S)
    if match is None:
        raise ValueError(f"missing Lean table {name}")
    return [int(entry.strip(), 0) for entry in match[1].split(",")]


def edge_index(i, j):
    return j * (j - 1) // 2 + i


def enumerate_graphs():
    types = read_table("gramTypeIds")
    conflicts = read_table("incompatibilityMasks")
    edges = [0] * 28
    states = Counter()
    seven = Counter()
    plan = []
    for j in range(8):
        for i in range(j):
            quartets = [
                (edge_index(a, b), edge_index(a, i), edge_index(b, i),
                 edge_index(a, j), edge_index(b, j))
                for a, b in combinations(range(i), 2)
            ]
            plan.append((i, j, quartets))

    def visit(k, blocked):
        states[k] += 1
        if k == 21:
            counts = tuple(edges[:21].count(c) for c in range(3))
            assert sum(1 <= count <= 7 for count in counts) >= 2
            if max(counts) <= 9:
                for v in range(7):
                    incident = [edges[edge_index(min(v, w), max(v, w))]
                                for w in range(7) if w != v]
                    assert all(incident.count(color) == 2 for color in range(3))
            seven[counts] += 1
        if k == 28:
            raise AssertionError(f"eight-vertex assignment survives: {edges}")

        i, j, quartets = plan[k]
        for color in range(3):
            edges[k] = color
            if i == 1 and j >= 3:
                previous = edges[edge_index(0, j - 1)] + 3 * edges[edge_index(1, j - 1)]
                if previous > edges[edge_index(0, j)] + 3 * color:
                    continue
            next_blocked = blocked
            for ab, ai, bi, aj, bj in quartets:
                code = edges[ab] + 3 * (edges[ai] + 3 * (edges[bi] + 3 * (
                    edges[aj] + 3 * (edges[bj] + 3 * color))))
                kind = types[code]
                if (next_blocked | conflicts[kind]) & (1 << kind):
                    break
                next_blocked |= conflicts[kind]
            else:
                visit(k + 1, next_blocked)

    visit(0, 0)
    assert sum(states.values()) == 48356
    assert seven == {(12, 6, 3): 9, (4, 12, 5): 20, (7, 7, 7): 3}
    print(f"{sum(states.values()):,} partial assignments, {sum(seven.values())} at seven vertices, 0 at eight")
    for counts, number in sorted(seven.items()):
        print(f"{counts}: {number} assignments")


if __name__ == "__main__":
    enumerate_graphs()
