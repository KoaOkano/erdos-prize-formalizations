# Rare distances for points on finitely many lines

Erdős and Pach asked whether the number of distances realized by at most $n$ unordered pairs must grow without bound for every set of $n$ points in the Euclidean plane. Here a distance counts only if two distinct points realize it. [Original question](https://www.erdosproblems.com/132) · [Registered counting conventions, by @YourFriendPollux](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/32ec902e/statements/erdos-132.lean)

**Line-cover theorem.** Suppose that $n$ distinct points lie on a union of $m\ge 1$ straight lines. For every integer $k\ge 1$ with $2m^2 k\le n$, at least $k$ distinct distances have multiplicity between one and $n$, inclusive. More precisely, each of the $k$ largest realized distances occurs at most $2m^2 k$ times. This gives a linear lower bound when $m$ is fixed. The lines may overlap at points, have arbitrary directions, and contain unequal numbers of points. [Lean proof](LineCovers.lean)

## Argument

Remove all points that attain the largest distance from some center, and repeat this operation on the remaining set. If a point survives $k$ rounds, any center sees at least $k$ strictly larger distances in the original set than its distance to that point. Thus both endpoints of a pair at one of the $k$ largest distances lie in the first $k$ rounds.

In each round, at most two points on any covering line can be removed. A point strictly between two others has distance to every center strictly smaller than the greater of the two endpoint distances. The first $k$ rounds therefore contain at most $2mk$ points. Each of these points has at most $2m$ neighbors at a fixed distance, since a circle meets each covering line in at most two points. Counting ordered incidences and dividing by two gives $2m^2 k$.

To see that $k$ distances exist, fix one of the points. Each positive distance from that point has at most $2m$ other points at that distance. Consequently $n-1\le 2mD$, where $D$ is the total number of distinct distances. For $n\ge 2m^2 k$ this forces $D\ge k$.

The same file proves a second sufficient condition for an arbitrary planar set. If it realizes at least $k$ distances and its first $k$ rounds contain $w$ points with $w^3\le n^2$, it has at least $k$ rare distances. The proof counts pairs of neighbors with a common center and uses the fact that two circles with different centers intersect in at most two points. A related published research note gives a convex-layer argument for the original problem. [Research note, sections 2–3](https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension)

Koa Okano (@KoaOkano) contributed this Lean formalization with OpenAI Codex. The unrestricted Erdős–Pach problem remains open.

## Verification

With [Formal Conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and its Mathlib cache installed, run the following command from that checkout.

```sh
lake env lean /absolute/path/to/Prize/Erdos132/LineCovers.lean
```

Lean 4.33.1 verifies the three main theorems and checks their axiom reports in the same file. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.
