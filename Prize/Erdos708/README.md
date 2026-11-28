# Product covers in intervals

Let $A$ be a nonempty finite set of integers at least two, let $M=\max A$, and let $I$ be any interval of $M$ consecutive integers. Write $\omega(a)$ for the number of distinct prime factors of $a$. There is a set $B\subseteq I$ with
$$
\prod_{a\in A}a\mid\prod_{b\in B}b,
\qquad |B|\le\sum_{a\in A}\omega(a).
$$
In particular, the conjectured $2|A|$ bound holds whenever the average of $\omega(a)$ is at most two. This includes all moduli of the form $p^e$ or $p^e q^f$, with arbitrary positive exponents. The full Erdős–Surányi problem allows arbitrary moduli. [Problem 708](https://www.erdosproblems.com/708) · [Signed interval theorem](IntegerIntervals.lean)

Let $h_2(n)$ be the least uniform cover size for $n$ moduli each having at most two **distinct** prime factors. For every $n\ge1$, Lean proves

$$2n-4(\lfloor\sqrt n\rfloor+1)\ \le h_2(n)\le 2n,\qquad \lim_{n\to\infty}\frac{h_2(n)}{n}=2.$$

The lower bound holds for the unrestricted problem as well. The examples already use squarefree products of two distinct primes. Erdős and Surányi proved the asymptotic lower bound in 1959. This formalization gives explicit finite bounds and checks the limit using the at-most definition on signed integer intervals. [Original lower bound, §9](https://www.renyi.hu/~p_erdos/1959-07.pdf#page=6) · [Formal bounds and limit](TwoFactorThreshold.lean)

## Proof

First take a positive interval $I=\{s+1,\ldots,s+M\}$. Fix a prime $p$. For each $a\in A$, consider the interval members divisible by $p^{v_p(a)}$. These sets satisfy Hall’s condition. In a nonempty subfamily, let $d$ be the smallest of its required prime powers. Every input $a$ in that subfamily is divisible by $d$ and satisfies $d\le a\le M$. The distinct integers $d\lfloor s/d\rfloor+a$ all belong to $I$ and are multiples of $d$. Hence the union of the allowed sets has at least the cardinality of the subfamily. Hall’s theorem gives a distinct representative for every input, for this fixed prime. [Matching proof](PrimeFactors.lean)

Keep the representative of $a$ for $p$ only when $p\mid a$, and take the union over all primes. This gives the stated cardinality bound. For each fixed $p$, its representatives are distinct and supply at least $\sum_{a\in A}v_p(a)$ factors of $p$. Coincidences between representatives chosen for different primes preserve the divisibility. For an entirely negative interval reflect its elements through zero. An interval containing zero has the one-element cover $\{0\}$. [Divisibility and transfer to integer intervals](IntegerIntervals.lean)

## Removing a common factor

Suppose the inputs are $g a$ for $a$ in a set $A$ of $n$ positive integers. Write $M=\max A$ and $w=\sum_{a\in A}\omega(a)$. In every interval of $gM$ consecutive integers, a cover of the scaled inputs exists with at most $\max(n,\min(M,w))$ elements. In particular, the proposed $2n$ bound holds when either $M\le 2n$ or $w\le 2n$, for every positive integer $g$. For example, it applies to $210p$ for any finite set of distinct primes $p$, even though each input can have five distinct prime factors. [Scaling theorem](Scaling.lean)

The interval contains $M$ consecutive multiples of $g$. Divide them by $g$ and choose a cover for the reduced inputs. If that cover has fewer than $n$ positions, extend it to $n$ using other positions in the same interval. Scaling the selected positions back multiplies the product by at least $n$ copies of $g$. Taking $g$ to be the gcd reduces any uniform bound $k\ge n$ to the case of positive inputs with gcd one, at the same cardinality. The reduced inputs may include one. [Reduction to gcd one](Primitive.lean)

## Bounds using how often primes occur

For a prime $p$, let $D_p$ be its exponent in the entire input product. Fix a positive integer $t$ with $t^3\le M$. For each input $a$, let $H_t(a)$ retain the full prime powers of $a$ for the primes with $D_p>t$. If $2nH_t(a)\le M$ for every input, every interval has a cover of at most $2n$ positions. Taking $t=\lfloor\sqrt[3]M\rfloor$ gives Theorem 3 of Qingzhen Hu’s manuscript. The Lean proof treats positive and negative interval starts. [Hu, §3](https://aixiv.science/abs/aixiv.261127.000002) · [High-demand theorem](HighDemand.lean)

To split an input $a\ge t$, take its least divisor $d\ge t$. A composite $d$ factors into two smaller divisors of $a$, each below $t$, so $d\le t^2$. Its complementary divisor is at most $M/t$. Each part first takes an unused interval multiple. If every multiple is occupied, those positions already meet the entire demand of any prime whose exponent the smaller replacement omits. The replacement has enough interval multiples to choose a fresh position. The same argument gives a cover of at most $n$ positions whenever each input’s full prime powers for the primes dividing another input have product at most $M/n$. This includes pairwise coprime inputs with arbitrarily many prime factors. [Selection proof and one-per-input bound](FactorDemand.lean)

## Large maxima

The same factor selection proves Haoyu Chen’s large-maximum result. For **every** input set with $M\ge (2n)^3$, at most $2n$ interval members suffice. Take $t=2n$. Each of the two parts per input is either small enough to have $2n$ available multiples, or is a prime $p>M/(2n)$ with $p^2>M$. In the latter case the number of inputs containing $p$ is at most $\lfloor M/p\rfloor$, which every interval can supply. [Chen’s paper and proof repository](https://github.com/chy4pro/erdos-708-explicit-upper-bounds/tree/dc150fd723184cc4e6f367aac6e7a8c9c7890f34) · [Signed interval proof](HighDemand.lean)

## Finite test for a fixed input size

For fixed positive $n$ and $k\ge2n$, the assertion that every input and every signed interval has a cover of at most $k$ positions is decidable. If $M\le k$, the entire interval suffices. Chen’s theorem handles $M\ge(2n)^3$. For each remaining $n$-element input set $A\subseteq\{2,\ldots,(2n)^3-1\}$, put $N=\prod_{a\in A}a$. Translating an interval by a multiple of $N$ preserves divisibility of the selected product, so starts from $0$ through $N-1$ suffice. Since $k<M$, a cover can be enlarged to exactly $k$ positions within each interval being tested.

The Lean function `checkUniformBudget n k` enumerates these cases. Its correctness theorem quantifies over every integer interval start, including negative starts. The source runs the test for $n=1$ and $k=2$. The search grows rapidly with $n$. [Decision procedure and correctness proof](FiniteTest.lean)

## Why the coefficient two is sharp

Set $m=\lfloor\sqrt n\rfloor+1$. Choose $2m$ primes in $[H,5H/4]$ and split them into two groups of $m$. Their cross-products give $m^2$ distinct squarefree semiprimes. Choose any $n$ of these for $A$. Chebyshev’s bound for the prime-counting function gives enough primes in some such interval for every $m$. [Prime intervals](ClosePrimes.lean) · [Construction of the examples](Sharpness.lean)

Let $D$ be the product of the $2m$ primes. Every input is less than $2H^2$, so a block of $\max A$ positive integers fits strictly between $D^2-H^2$ and $D^2+H^2$. Away from $D^2$, a block member can supply at most one factor from the chosen primes, counting multiplicity. Otherwise the product of two chosen primes divides its nonzero difference from $D^2$, whose absolute value is less than $H^2$. The centre supplies two copies of each prime. Covering the $2n$ factors in the input product therefore requires at least $2n-4m$ positions. [Prime-factor count](PrimeWeight.lean)

## What happens with an exact common size

For **every** $n\ge6$ there is no integer $k$ for which all inputs and intervals have a cover of exactly $k$ elements. The inputs $\{2,\ldots,n+1\}$ force $k\le n+1$. From $n=26$ on the semiprime lower examples force $k\ge n+2$. For $6\le n\le25$, a single interval of 1,591 integers suffices. Start with the six products of one of $29,31,37$ and one of $41,43$. Each additional multiple of 41 raises the certified lower bound by one. The proof checks all 1,591 positions in Lean. The six-input obstruction follows Haoyu Chen’s complete bipartite construction. [Finite certificate](SmallObstruction.lean) · [All sizes from six](ExactSize.lean) · [Chen’s construction](https://github.com/chy4pro/erdos-708-explicit-upper-bounds)

For the exact-cardinality predicate in the pinned LeftToSolve statement, the set of admissible sizes is therefore empty for $n\ge6$ and its natural infimum is zero. The original source also implicitly quantifies over every filter on the naturals. For every positive input size any admissible exact size is at most $n+1$, and the empty infimum supplies zero in the remaining case. This gives $g(n)\le2n$ pointwise, including $n=0$. Consequently the literal theorem, inspected with `type_of%` from the complete pinned Git object, holds in every filter. Its axiom audit excludes the admitted proof in the original statement file. The at-most problem above has an actual cover for every instance and its unrestricted asymptotic upper bound remains open. [Registry comparison](RegistryExact.lean) · [Existing statement correction](https://github.com/lefttosolve2/open-math-agents/issues/6641)

Koa Okano (@KoaOkano) contributed the Lean proofs with OpenAI Codex. Erdős and Surányi posed the interval-product problem. John Tripodo discusses both cardinality conventions and their relation to the small cases. [Erdős and Surányi, 1959](https://www.renyi.hu/~p_erdos/1959-07.pdf) · [Tripodo, §1](https://hexagonmath.org/pdf/2611.00694v1)

## Verification

In the pinned [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its Mathlib cache available, run

```sh
lake env bash /path/to/erdos-prize-formalizations/Prize/Erdos708/check.sh
```

Pass the path to a [LeftToSolve checkout at 2984144](https://github.com/lefttosolve2/open-math-agents/tree/2984144b7dce245fb9dea961d428de4809d60a39) as the argument to `check.sh` to include the exact-cardinality registry comparison.

Lean 4.33.1 checks the matching, the signed intervals, the reduction to gcd one, the lower examples, and the asymptotic limit. The guarded axiom reports allow only `propext`, `Classical.choice`, and `Quot.sound`.
