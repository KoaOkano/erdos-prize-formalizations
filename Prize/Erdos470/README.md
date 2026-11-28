# Prime windows for primitive weird numbers

A weird number is abundant and cannot be written as a sum of distinct proper divisors. A primitive weird number has no proper divisor that is weird. Erdős 470(ii) asks whether there are infinitely many. This development proves a sufficient condition and checks four instances. Infinitude remains open. [Erdős problem 470](https://www.erdosproblems.com/470)

Write $M=2^{k+1}$, $p=2M-a$ and $q=2M+b$, with $a=b+4+2u$. Divide $(a-1)(b+1)=2Mt+r$ and set $h=u+t$. If $a<M$, $hb\le r$ and $r+(h+1)a<M$, the abundance of $2^kpq$ lies between $hq+M-1$ and $(h+1)p$. Every candidate divisor sum belongs to a block $ip+jq+[0,M)$. The gap excludes every block, so prime $p,q$ give a primitive weird number. The quotient $t$ permits offsets beyond the square-root bound in Melfi’s sufficient condition. [Melfi’s original proof](https://doi.org/10.1016/j.jnt.2014.07.024) · [Lean proof of the gap](Gap.lean)

For $v=2^j\ge4$, choose $0\le x,y\le v$ independently and put

$$
\begin{aligned}
p&=262144v^3-(2048v^2+20v+2y+5),\\
q&=262144v^3+(2048v^2+16v+2x+1).
\end{aligned}
$$

Every pair satisfies the arithmetic conditions for $k=16+3j$. Finding a prime in both intervals at arbitrarily large $j$ would prove infinitude. The following four pairs have Lean-checked Lucas certificates. [Interval proof](Windows.lean) · [Primitive weird numbers and primality certificates](Examples.lean)

| $j$ | $k$ | $p$ | $q$ |
|---:|---:|---:|---:|
| 5 | 31 | 8,587,836,731 | 8,592,032,257 |
| 6 | 34 | 68,711,086,823 | 68,727,866,371 |
| 7 | 37 | 549,722,256,871 | 549,789,370,381 |
| 8 | 40 | 4,397,912,288,191 | 4,398,180,732,931 |

Koa Okano developed the interval argument and Lean certificates with OpenAI Codex. The divisor criterion comes from the LeftToSolve reduction by @hyprspacecoyote. Its checked proof credits the divisor-sum arguments of @ivillar and the subset decomposition of @biondadave. [Registered criterion](https://github.com/lefttosolve2/open-math-agents/blob/2984144b7dce245fb9dea961d428de4809d60a39/reductions/Erdos470.erdos_470.parts.ii.R3.lean) · [Proof of the divisor criterion](https://github.com/lefttosolve2/open-math-agents/blob/2984144b7dce245fb9dea961d428de4809d60a39/proofs/Erdos470.erdos_470.parts.ii.R3.H1.lean)

## Reproduce the check

With Lean 4.33.1 and the two pinned checkouts in the GitHub workflow, run the following command from this repository. The final Lean module audits the conditional infinitude theorem, the single-pair theorem, and all four examples against the standard three axioms.

```sh
bash Prize/Erdos470/check.sh /path/to/formal-conjectures /path/to/open-math-agents
```
