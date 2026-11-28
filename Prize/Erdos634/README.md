# Prime counts in triangle tilings

Beeson and Roșu proved that a triangle can be cut into a prime number $p$ of congruent triangles precisely when $p=2$, $p=3$, or $p\equiv1\pmod4$. LeftToSolve asks for the exclusion of primes $p>3$ congruent to $3$ modulo $4$. Erdős’s broader question asks for the full set of tile counts, including composite numbers. [Beeson and Roșu, Theorem 42 and Corollary 43](https://arxiv.org/abs/2607.23453) · [Registered question](https://lefttosolve.com/p/erdos-634) · [Original question](https://www.erdosproblems.com/634)

Koa Okano (@KoaOkano) contributed the translation between the two geometric definitions with OpenAI Codex. The original prime-count proof is by Michael Beeson and Grigore Roșu. Their Lean proof uses Vico Bonfioli’s geometry and classification library. The registered statement is by @adammcarter. [Original formal proof](https://github.com/mjbeeson/TriangleTilingPrimeLean/blob/7880520e81b39e48af61ebf59548ccccfe2d8371/TriangleTiling/Laczkovich/PrimeMain.lean#L142) · [Bonfioli’s library](https://github.com/ElVec1o/formalizing-triangle-tiling-in-lean/tree/d7281309fe69632fa19309f9fcd4dee6da7f03e3)

The translation takes the vertices of each registered simplex as the vertices of a geometric triangle. Its convex hull is the simplex’s closed interior. A point in the topological interior has three strictly positive barycentric coordinates summing to one, hence belongs to the simplex’s open interior. Disjointness therefore carries over. Equality of pairwise side lengths gives the plane isometry required by the published definition. Applying Theorem 42 to this dissection gives the desired residue. [Geometric translation](Dissection.lean) · [Application](Proof.lean)

## Verification

Using the authors’ Lean 4.30.0 checkout at the revision linked above, run the two checks from this repository.

```sh
python3 verify.py 634-geometry /path/to/TriangleTilingPrimeLean
python3 verify.py 634 /path/to/TriangleTilingPrimeLean
```

The first check audits the passage from a simplex tiling to a congruent dissection. The second compiles the authors’ prime theorem and audits the registered prime-count conclusion. For memory-constrained machines, the authors document a serial build of the classification before running the second check. [Build instructions](https://github.com/mjbeeson/TriangleTilingPrimeLean/tree/7880520e81b39e48af61ebf59548ccccfe2d8371#building)

The registry comparison uses Lean 4.33.1. It reads the original statement from LeftToSolve’s pinned Git object and verifies equality of the two theorem types by reflexivity. The axiom audit also checks that the comparison does not use the registry’s admitted proof. [Registered statement](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/da942fcbcd485eb0c2abd945b618003f9eee41bb/statements/erdos-634.lean) · [Public geometry check](https://github.com/KoaOkano/erdos-prize-formalizations/actions/runs/46112006525/job/140877394233)

```sh
python3 verify.py 634-registry /path/to/formal-conjectures --lefttosolve /path/to/open-math-agents
```
