# Lean proofs for Erdős problem statements

This repository connects published theorems to the statements of Erdős problems 20 and 114 in Formal Conjectures. KoaOkano contributed the Lean translations with OpenAI Codex. Each original proof is imported from its authors’ repository.

| Problem | Mathematical result and original Lean proof | Translation |
| --- | --- | --- |
| 20, the sunflower conjecture | OpenAI, *An exponential bound for sunflowers*, November 24, 2026. [Paper and scope of the Lean proof](https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/An-exponential-bound-for-sunflowers-November-24-2026) | [Finite-family bound to the extremal threshold](Prize/Erdos20/Threshold.lean) · [Application to the published theorem](Prize/Erdos20/Proof.lean) |
| 114, the Erdős–Herzog–Piranian lemniscate conjecture | Teng Zhang, *A proof of the Erdős–Herzog–Piranian lemniscate conjecture*. [Paper](https://arxiv.org/abs/2611.12830) · [Original Lean proof](https://github.com/zhangteng2000/ehp-lemniscate-verification-20261108/blob/f40d41fa0a73b47d19f36574ed06c0fab387b5f1/lean/EHP/MainTheorem.lean) | [Level sets to polynomial evaluation](Prize/Erdos114/Statement.lean) · [Application to Zhang’s theorem](Prize/Erdos114/Proof.lean) |

For problem 20, write $f(n,k)$ for the smallest size of an $n$-uniform family that forces a $k$-petal sunflower. A finite-family base $D$ for $r=\max(3,k)$ petals gives $f(n,k)\le D^n+1$. When $n>0$, this is strictly less than $(D+2)^n$. The Lean proof passes between finite sets and sets of sets on an arbitrary ground type, then takes exactly $k$ petals. This gives the qualitative exponential bound asked for in problem 20.

For problem 114, Zhang’s theorem gives both the length inequality and its equality cases. The registry asks for the inequality in every positive degree. The translation takes the first conclusion and evaluates the model polynomial $X^n-1$ at $z$. Both statements measure length using one-dimensional Hausdorff measure.

## Verification

The two source proofs and the registry use different Lean versions. Run each check with its own pinned checkout and toolchain. The checker compiles the local Lean files in a temporary directory, imports the compiled result, and rejects dependencies on axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.

| Check | Upstream Git checkout and commit | Lean |
| --- | --- | --- |
| `registry` | [google-deepmind/formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) | 4.33.1 |
| `20` | [openai/math at 92b516e](https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean) | 4.34.1 |
| `114` | [Zhang’s verification repository at f40d41f](https://github.com/zhangteng2000/ehp-lemniscate-verification-20261108/tree/f40d41fa0a73b47d19f36574ed06c0fab387b5f1/lean) | 4.35.0 |

Install the dependencies using the instructions in the corresponding upstream checkout. With Python 3 and `lake` available, run the following commands from this repository. Pass the path to each Git repository’s root.

```sh
python verify.py registry /path/to/formal-conjectures
python verify.py 20 /path/to/openai-math
python verify.py 114 /path/to/ehp-lemniscate-verification-20261108
```

The Linux check for problem 114 divides the 4,542 native EHP dependencies of `EHP.MainTheorem` between six certificate builds and a final build. Each certificate job runs Lake on the original source files at the pinned commit. The last job restores their outputs and traces, asks Lake to compile `EHP.MainTheorem`, and runs the same unconditional theorem and axiom check as the local command above. To see the division of work, run `python lemniscate_shards.py /path/to/ehp-lemniscate-verification-20261108`.

**Verification record, November 28, 2026.** Lean 4.33.1 checked the two translations and found only the three standard axioms above. It also checked that both local statements are definitionally equal to the types of the original registry declarations. The comparison inspects the declaration types and uses neither admitted proof. Independent builds of the full external proofs are in progress. [Registry check](RegistryCheck.lean) · [OpenAI’s comparator specification](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/ComparatorChallenges/Sunflower.json) · [Zhang’s upstream verification record](https://github.com/zhangteng2000/ehp-lemniscate-verification-20261108/blob/f40d41fa0a73b47d19f36574ed06c0fab387b5f1/lean/verification.json)

The registry definitions in `Statement.lean` are adapted from Formal Conjectures under its [Apache 2.0 license](LICENSE.formal-conjectures).

### Building just the sunflower proof on Linux

The public source contains many independent papers. The following commands create a Lake workspace for the sunflower theorem with the exact Mathlib revision, two external proof libraries, and compatibility patches specified by OpenAI. Use a clean checkout of the pinned revision and run these commands from this repository.

```sh
python3 sunflower_package.py /path/to/openai-math sunflower-build
cd sunflower-build
lake exe cache get
lake build +Prize.Erdos20.Proof:olean
lake env lean ../Prize/Erdos20/Audit.lean
```

The final command checks the axiom report for the registered statement after applying the fully compiled source theorem. GitHub runs up to three successive build stages. Each timed stage saves completed modules for the next one. The workflow passes only when the full theorem builds and the axiom audit succeeds. A rerun can reuse the last checkpoint.
