# Rare distances in finite planar sets

Erdős and Pach asked whether the number of distances realized by at most $n$ unordered pairs must grow without bound for every set of $n$ points in the Euclidean plane. Here a distance counts only if two distinct points realize it. [Original question](https://www.erdosproblems.com/132) · [Registered counting conventions, by @YourFriendPollux](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/32ec902e/statements/erdos-132.lean)

**Line-cover theorem.** Suppose that $n$ distinct points lie on a union of $m\ge 1$ straight lines. For every integer $k\ge 1$ with $2m^2 k\le n$, at least $k$ distinct distances have multiplicity between one and $n$, inclusive. More precisely, each of the $k$ largest realized distances occurs at most $2m^2 k$ times. This gives a linear lower bound when $m$ is fixed. The lines may overlap at points, have arbitrary directions, and contain unequal numbers of points. [Lean proof](LineCovers.lean)

## Argument

Remove all points that attain the largest distance from some center, and repeat this operation on the remaining set. If a point survives $k$ rounds, any center sees at least $k$ strictly larger distances in the original set than its distance to that point. Thus both endpoints of a pair at one of the $k$ largest distances lie in the first $k$ rounds.

In each round, at most two points on any covering line can be removed. A point strictly between two others has distance to every center strictly smaller than the greater of the two endpoint distances. The first $k$ rounds therefore contain at most $2mk$ points. Each of these points has at most $2m$ neighbors at a fixed distance, since a circle meets each covering line in at most two points. Counting ordered incidences and dividing by two gives $2m^2 k$.

To see that $k$ distances exist, fix one of the points. Each positive distance from that point has at most $2m$ other points at that distance. Consequently $n-1\le 2mD$, where $D$ is the total number of distinct distances. For $n\ge 2m^2 k$ this forces $D\ge k$.

The same file proves a second sufficient condition for an arbitrary planar set. If it realizes at least $k$ distances and its first $k$ rounds contain $w$ points with $w^3\le n^2$, it has at least $k$ rare distances. The proof counts pairs of neighbors with a common center and uses the fact that two circles with different centers intersect in at most two points. A related published research note gives a convex-layer argument for the original problem. [Research note, sections 2–3](https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension)

## Five and six points

Every set of five or six planar points has at least two rare distances. The proof uses the registered counting conventions and the counting inequality formalized by @TanmayPatil-1. [Lean proof](SmallSets.lean) · [Counting inequality](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/32ec902e57c3970283d0d9d9dd3124370c38d666/reductions/erdos-132.R1.lean)

For a set with only two positive distances, the squared distance matrix gives a Gram matrix of rank at most two. Its minors exclude a point with three neighbors at the same distance in any five-point subset. The proof checks all 128 assignments of the seven undetermined distances using polynomial identities. Each point of a five-point two-distance set consequently has two neighbors of each kind. Five is the classical maximum size of a planar two-distance set. [Erdős and Fishburn, *Maximum planar sets that determine k distances*](https://doi.org/10.1016/0012-365X%2895%2900153-N)

For six points, a failure would force three distances with multiplicities 7, 7, and 1. Removing either endpoint of the unique pair would give a five-point two-distance set. Each of the four shared points must then see both removed endpoints at the same distance, since the degree of each kind is two in both five-point sets. All four points would lie on the perpendicular bisector. Distances from an endpoint of four collinear points already give three positive lengths.

## Seven and eight points

Koa Okano formalized a reduction of both sizes to one explicit finite calculation. Normalize the three squared distances to $1$, $1+s$, and $1+s+t$, with $s,t>0$. The three displacement vectors from a point to three others in the plane have Gram determinant zero. The $729$ assignments of three colours to six edges yield $66$ distinct polynomials. Lean checks the coefficient identities and $225$ incompatibility certificates. Each certificate gives a polynomial combination with nonnegative coefficients and at least one positive coefficient, so the polynomials involved cannot both vanish at positive $s,t$. [Gram calculation](SevenShape.lean) · [Certificate checks](SevenTables.lean) · [Incompatibility proof](SevenRules.lean)

The finite enumeration orders the vertices after the first two by the pair of colours they see at these two anchors. Adding edges in this order visits 48,356 partial assignments. At seven vertices 32 assignments survive the polynomial tests. Their colour counts are $(12,6,3)$, $(4,12,5)$, or $(7,7,7)$. In the last case every vertex has two neighbours of each colour. At eight vertices no assignment survives. The enumeration uses necessary conditions, so some surviving colourings might have no planar realization. The classical classification identifies the two realizable seven-point three-distance sets. [Reproducible enumeration](check_three_distances.py) · [Erdős and Fishburn](https://doi.org/10.1016/0012-365X%2895%2900153-N)

For seven points these counts force at least two rare distances. For eight points a counterexample must have one distance of multiplicity one and three of multiplicity nine. Deleting either endpoint of the unique pair gives a seven-point three-distance set with all counts at most nine. Each of the six shared vertices then sees the two deleted endpoints at the same distance. The six vertices would lie on one perpendicular bisector, where they determine at least five lengths. Lean checks both geometric implications under the finite hypothesis `VerifiedSeeds`. The accompanying Python program completes the enumeration. [Lean reduction and axiom audit](SevenConditional.lean) · [Eight-point argument](EightPoints.lean)

The Lean enumeration splits the first five edge colours into 243 prefixes. For each prefix, `decide_cbv` produces proof terms checked by the kernel. Nine groups cover every choice of the first two colours. GitHub builds the groups independently and passes their compiled theorems to the final axiom audit. [Certificate generation](check_seeds.py) · [Coverage of the nine groups](SevenCertificates.lean) · [The three geometric conclusions](CheckedSets.lean)

Koa Okano (@KoaOkano) contributed these Lean proofs with OpenAI Codex. Independent work by Tomasz Tarłowski also formalizes the five- and six-point cases. A research note gives small-order proofs using the classical classification. The unrestricted Erdős–Pach problem remains open. [Tarłowski’s formalization](https://github.com/tomasztarlowski/erdos-132-rare-distances) · [Small-order arguments, sections 4–5](https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension)

## Verification

With [Formal Conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and its Mathlib cache installed, run the following command from that checkout.

```sh
lake env lean /absolute/path/to/Prize/Erdos132/LineCovers.lean
```

Lean 4.33.1 verifies the three main theorems and checks their axiom reports in the same file. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.

For the small-set proofs, also clone LeftToSolve’s `open-math-agents` repository. From this proof repository run the commands below. The shell script reads the registered statement and counting inequality at their pinned revision and builds the nine prefix groups sequentially. The Python command independently enumerates the allowed colourings.

```sh
bash Prize/Erdos132/check-small-sets.sh /path/to/formal-conjectures /path/to/open-math-agents .
python3 Prize/Erdos132/check_three_distances.py
```
