# Product covers in intervals

Let $A$ be a nonempty finite set of integers at least two, let $M=\max A$, and let $I$ be any interval of $M$ consecutive integers. Write $\omega(a)$ for the number of distinct prime factors of $a$. There is a set $B\subseteq I$ with
$$
\prod_{a\in A}a\mid\prod_{b\in B}b,
\qquad |B|\le\sum_{a\in A}\omega(a).
$$
In particular, the conjectured $2|A|$ bound holds whenever the average of $\omega(a)$ is at most two. This includes all moduli of the form $p^e$ or $p^e q^f$, with arbitrary positive exponents. The full Erdős–Surányi problem allows arbitrary moduli. [Problem 708](https://www.erdosproblems.com/708) · [Signed interval theorem](IntegerIntervals.lean)

## Proof

First take a positive interval $I=\{s+1,\ldots,s+M\}$. Fix a prime $p$. For each $a\in A$, consider the interval members divisible by $p^{v_p(a)}$. These sets satisfy Hall’s condition. In a nonempty subfamily, let $d$ be the smallest of its required prime powers. Every input $a$ in that subfamily is divisible by $d$ and satisfies $d\le a\le M$. The distinct integers $d\lfloor s/d\rfloor+a$ all belong to $I$ and are multiples of $d$. Hence the union of the allowed sets has at least the cardinality of the subfamily. Hall’s theorem gives a distinct representative for every input, for this fixed prime. [Matching proof](PrimeFactors.lean)

Keep the representative of $a$ for $p$ only when $p\mid a$, and take the union over all primes. This gives the stated cardinality bound. For each fixed $p$, its representatives are distinct and supply at least $\sum_{a\in A}v_p(a)$ factors of $p$. Coincidences between representatives chosen for different primes preserve the divisibility. For an entirely negative interval reflect its elements through zero. An interval containing zero has the one-element cover $\{0\}$. [Divisibility and transfer to integer intervals](IntegerIntervals.lean)

## Removing a common factor

Suppose the inputs are $g a$ for $a$ in a set $A$ of $n$ positive integers. Write $M=\max A$ and $w=\sum_{a\in A}\omega(a)$. In every interval of $gM$ consecutive integers, a cover of the scaled inputs exists with at most $\max(n,\min(M,w))$ elements. In particular, the proposed $2n$ bound holds when either $M\le 2n$ or $w\le 2n$, for every positive integer $g$. For example, it applies to $210p$ for any finite set of distinct primes $p$, even though each input can have five distinct prime factors. [Scaling theorem](Scaling.lean)

The interval contains $M$ consecutive multiples of $g$. Divide them by $g$ and choose a cover for the reduced inputs. If that cover has fewer than $n$ positions, extend it to $n$ using other positions in the same interval. Scaling the selected positions back multiplies the product by at least $n$ copies of $g$. Taking $g$ to be the gcd reduces any uniform bound $k\ge n$ to the case of positive inputs with gcd one, at the same cardinality. The reduced inputs may include one. [Reduction to gcd one](Primitive.lean)

Koa Okano (@KoaOkano) contributed the Lean proofs with OpenAI Codex. Erdős and Surányi posed the interval-product problem. John Tripodo discusses the at-most and exact cardinality conventions in his work on the small cases. The universally quantified bound here uses the at-most convention. [Erdős and Surányi, 1959](https://users.renyi.hu/~p_erdos/1959-07.pdf) · [Tripodo, §1](https://hexagonmath.org/pdf/2611.00694v1) · [Registry statement issue](https://github.com/lefttosolve2/open-math-agents/issues/6641)

## Verification

In the pinned [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its Mathlib cache available, run

```sh
lake env bash /path/to/erdos-prize-formalizations/Prize/Erdos708/check.sh
```

Lean 4.33.1 checks the matching, the signed intervals, the scaling argument, and the reduction to gcd one. The guarded axiom reports allow only `propext`, `Classical.choice`, and `Quot.sound`.
