"""Search the excess-630 equation with six distinct prime divisors above 630.

Use --first and --last to partition the possible smallest prime. A finite
prime bound is imposed only on the fifth prime. The last prime and every
exponent have bounds obtained from the current divisor-sum ratios.
"""

import argparse
from bisect import bisect_left
from dataclasses import dataclass
from math import isqrt, prod

from search_five import Counts, first_primes_through, reject_exponent_boxes


@dataclass
class SixCounts(Counts):
    prefixes: int = 0


def fifth_limit():
    # At least two primes remain after the first four. If p is the fifth,
    # their limiting abundancies are both at most p/(p-1).
    first = first_primes_through(647)
    assert first == [631, 641, 643, 647]
    numerator = 32656 * prod(first)
    denominator = 32865 * prod(p-1 for p in first)
    p = 631
    while numerator*p*p > denominator*(p-1)**2:
        p += 1
    return p


def verify_six(first=631, last=1000):
    # The six limiting factors already fall short if the smallest prime is
    # above 1000. A lower first or higher last also gives the same coverage.
    assert 32656*1001**6 <= 32865*1000**6
    limit = fifth_limit()
    primes = first_primes_through(limit)
    prime_set = set(primes)
    counts = SixCounts()

    def check_candidate(prefix, q):
        if q <= limit:
            if q not in prime_set:
                return
        else:
            # Necessary conditions retain every prime; a pseudoprime only
            # adds an exponent check. Confirm primality if an equation holds.
            if any(q % r == 0 for r in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)):
                return
            if pow(2, q-1, q) != 1:
                return
        counts.prime_tuples += 1
        try:
            reject_exponent_boxes((*prefix, q), counts)
        except ArithmeticError:
            if all(q % p for p in range(3, isqrt(q)+1, 2)):
                raise

    def finish(prefix, lower_num, lower_den, upper_den):
        # Tighten the first five exponent ranges until the sixth prime has a
        # short integer interval. Each resulting tuple is checked at *all*
        # exponents, independently of which prefix range produced it.
        powers = list(prefix)
        sums = [p+1 for p in prefix]
        seen = set()

        def visit(free, ln, ld, un, ud):
            lower_deficit = 32865*ld - 32656*ln
            if lower_deficit <= 0:
                return
            low = max(prefix[-1]+1, (32656*ln-105+lower_deficit-1)//lower_deficit)
            upper_deficit = 32865*ud - 32656*un
            high = (32865*ud-1)//upper_deficit if upper_deficit > 0 else None
            if high is not None and (high-low <= 12 or not free):
                for q in range(low | 1, high+1, 2):
                    if q not in seen:
                        seen.add(q)
                        check_candidate(prefix, q)
                return
            assert free, "a fixed prefix must give a finite upper endpoint here"
            i = min(free, key=lambda j: powers[j]*prefix[j])
            p, power, sigma = prefix[i], powers[i], sums[i]
            visit(free-{i}, ln, ld, un//p*sigma, ud//(p-1)*power)
            powers[i] = power*p
            sums[i] = sigma+powers[i]
            visit(free, ln//sigma*sums[i], ld*p, un, ud)
            powers[i], sums[i] = power, sigma

        visit(set(range(len(prefix))), lower_num, lower_den, lower_den, upper_den)

    def extend(prefix, start, lower_num, prime_product, upper_den):
        left = 6-len(prefix)
        if left == 2:
            # Adding p at exponent one must still leave room for the last prime.
            deficit = 32865*prime_product-32656*lower_num
            if deficit <= 0:
                return
            low = (32656*lower_num-105+deficit-1)//deficit
            start = max(start, bisect_left(primes, low))
        for index in range(start, len(primes)):
            p = primes[index]
            if not prefix and not first <= p <= last:
                continue
            if 32656*prime_product*p**left <= 32865*upper_den*(p-1)**left:
                break
            if left == 2:
                counts.prefixes += 1
                finish((*prefix, p), lower_num*(p+1), prime_product*p, upper_den*(p-1))
            else:
                extend((*prefix, p), index+1, lower_num*(p+1), prime_product*p, upper_den*(p-1))
    extend((), 0, 1, 1, 1)
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=631)
    parser.add_argument("--last", type=int, default=1000)
    args = parser.parse_args()
    if args.first > args.last:
        parser.error("--first exceeds --last")
    result = verify_six(args.first, args.last)
    print(f"Smallest prime in [{args.first}, {args.last}].")
    print(f"Five-prime prefixes: {result.prefixes:,}")
    print(f"Terminal candidates: {result.prime_tuples:,}")
    print(f"Exponent ranges: {result.exponent_boxes:,}")
    print("No multiplier in this interval satisfies the equation.")

