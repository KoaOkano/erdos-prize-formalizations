# Odd weird numbers and the excess-630 construction

Erdős 470(i) asks for an odd abundant integer that cannot be expressed as a sum of distinct proper divisors. ProofAtlas records a construction with the deficient core $98595=315\cdot313$. If every prime divisor of $t$ exceeds $630$ and

$$32656\,\sigma(t)=32865t+105,$$

then $98595t$ is odd and weird. Here $\sigma$ is the sum of positive divisors. Koa Okano formalized this implication with OpenAI Codex. The existence of a suitable multiplier is open. [Source of the equation](https://www.proofatlas.ai/collaboration/odd-weird-numbers/) · [Erdős problem 470](https://www.erdosproblems.com/470) · [Lean proof](OddExcess.lean)

The equation gives $\sigma(98595t)-2(98595t)=630$. If some proper divisors summed to $98595t$, their complement among the proper divisors would sum to $630$. Every member of this complement would then divide $98595$. Unless both $313$ and $315$ are chosen, the sum is at most $624$. Choosing both leaves $2$, which the other distinct odd divisors cannot supply.

## Five prime factors

An exhaustive integer calculation rules out $t$ with exactly five distinct prime factors and arbitrary positive exponents. It checks 130,580 candidate prime tuples in 2,159,842 exponent ranges. Its largest lower exponent was four. The corresponding range includes every exponent four or larger. [Reproducible Python calculation](search_five.py)

To see why the calculation terminates with the entire five-prime case covered, write $p_1<\dots<p_5$. For $p^e$, the ratio $\sigma(p^e)/p^e$ increases from $1+1/p$ towards $p/(p-1)$. The first four primes above $630$ are $631,641,643,647$. The product $U$ of their limiting ratios is strictly below $H=32865/32656$. Hence $H<U p_5/(p_5-1)$ and $p_5<H/(H-U)$, which gives $p_5\le7745$.

For a given tuple the program bounds

$$32656\prod_i\frac{\sigma(p_i^{e_i})}{p_i^{e_i}}-\frac{105}{\prod_i p_i^{e_i}}.$$

The expression increases in each exponent. Its value at the five lower exponents is a lower bound. An upper bound uses $p/(p-1)$ for every free factor and drops the negative term. When these bounds exclude $32865$, the entire range is discarded. Otherwise one exponent is either fixed at its current value or increased by at least one. The program checks both branches with integer arithmetic.

The Lean theorem states that every multiplier satisfying the equation has at least six distinct prime factors. For four or fewer, the limiting ratio is at most $(631/630)^4 < 32865/32656$. For five factors, Lean derives bounds of $784,834,928,1193,7745$ on the increasing primes. It then checks 89 intervals for the second prime, across all 23 possibilities for the smallest prime. Each time the calculation raises an exponent, that branch covers **every** larger exponent. An unresolved branch makes the check fail. All numerical proofs use Lean's kernel. [Support bound](FivePrimes.lean) · [Prime bounds](FiveWindows.lean) · [Exponent bounds and proof of the checker](FiveCertificate.lean) · [Coverage of the 89 intervals](FiveRanges.lean)

## Last-prime identity

For a prefix $m$ write $C=32656\sigma(m)$ and $D=32865m-C$. If its remaining factor is $q^a$ with $a\ge1$ and prime $q\nmid m$, summing the geometric progression gives

$$ (C+D-Dq)q^a=C+105(q-1),\qquad C-105\le Dq<C+D. $$

This bounds the possible prime before computing the exponent. [Lean proof](Terminal.lean)

## Reproduction

From a checkout of [Formal Conjectures at the pinned revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), with its Lean 4.33.1 toolchain and Mathlib cache, run the following commands. The last command builds the interval certificates and checks the final theorem's transitive axiom list. The output directory holds the compiled modules.

```sh
lake env lean /path/to/Prize/Erdos470/OddExcess.lean
lake env lean /path/to/Prize/Erdos470/Terminal.lean
lake env python3 /path/to/Prize/Erdos470/check_five.py /tmp/erdos470-olean
```

Run `python3 Prize/Erdos470/search_five.py` from this repository to reproduce the independent Python enumeration.
