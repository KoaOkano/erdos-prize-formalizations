"""Exact integer exclusion of five-prime multipliers for the excess-630 equation.

All primes exceed 630 and their exponents are positive. A free exponent represents
every possible higher value. No bound on an actual multiplier is assumed.
"""
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from math import isqrt, prod


@dataclass
class Counts:
    prime_tuples: int = 0
    exponent_boxes: int = 0
    largest_lower_exponent: int = 1


def first_primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p + 1)
    return [p for p in range(631, limit + 1) if sieve[p]]


def reject_exponent_boxes(primes, counts):
    def visit(free, exponents, powers, divisor_sums, lower_num, lower_den, upper_num, upper_den):
        counts.exponent_boxes += 1
        difference = 32656*lower_num - 32865*lower_den - 105
        if difference == 0:
            witness = list(zip(primes, exponents))
            raise ArithmeticError(f"Multiplier solution with factors {witness}")
        if difference > 0 or not free or 32656*upper_num <= 32865*upper_den:
            return
        # Every remaining assignment either fixes this exponent at its
        # current value or increases it by at least one.
        index = min(free, key=lambda i: powers[i]*primes[i])
        p = primes[index]
        power = powers[index]
        divisor_sum = divisor_sums[index]
        visit(free-{index}, exponents, powers, divisor_sums, lower_num, lower_den,
              upper_num//p*divisor_sum, upper_den//(p-1)*power)

        new_power = p*power
        new_sum = divisor_sum + new_power
        powers[index] = new_power
        divisor_sums[index] = new_sum
        exponents[index] += 1
        counts.largest_lower_exponent = max(counts.largest_lower_exponent, exponents[index])
        visit(free, exponents, powers, divisor_sums,
              lower_num//divisor_sum*new_sum, lower_den*p, upper_num, upper_den)
        exponents[index] -= 1
        powers[index] = power
        divisor_sums[index] = divisor_sum

    powers = list(primes)
    divisor_sums = [p+1 for p in primes]
    size = len(primes)
    visit(set(range(size)), [1]*size, powers, divisor_sums, prod(divisor_sums), prod(powers),
          prod(primes), prod(p-1 for p in primes))


def verify_five():
    # The product of the four largest permissible limiting Euler factors
    # is still below 32865/32656. It bounds the fifth prime for every tuple.
    first = first_primes_through(647)
    assert first == [631, 641, 643, 647]
    upper_num = prod(first)
    upper_den = prod(p-1 for p in first)
    deficit = 32865*upper_den - 32656*upper_num
    assert deficit > 0
    maximum = (32865*upper_den-1)//deficit
    primes = first_primes_through(maximum)
    counts = Counts()

    def enumerate_primes(prefix, start, lower_num, prime_product, upper_den):
        left = 5-len(prefix)
        if left == 1:
            lower_deficit = 32865*prime_product - 32656*lower_num
            upper_deficit = 32865*upper_den - 32656*prime_product
            assert min(lower_deficit, upper_deficit) > 0
            low = (32656*lower_num-105 + lower_deficit-1)//lower_deficit
            high = (32865*upper_den-1)//upper_deficit
            first_index = max(start, bisect_left(primes, low))
            for q in primes[first_index:bisect_right(primes, high)]:
                counts.prime_tuples += 1
                reject_exponent_boxes((*prefix, q), counts)
            return
        for index in range(start, len(primes)-left+1):
            p = primes[index]
            # Each of the remaining limiting factors is at most p/(p-1).
            if 32656*prime_product*p**left <= 32865*upper_den*(p-1)**left:
                break
            enumerate_primes((*prefix,p),index+1,lower_num*(p+1),prime_product*p,upper_den*(p-1))

    enumerate_primes((),0,1,1,1)
    return maximum, counts


if __name__ == "__main__":
    maximum, counts = verify_five()
    print(f"Largest possible fifth prime is at most {maximum}.")
    print(f"Checked {counts.prime_tuples:,} prime tuples in {counts.exponent_boxes:,} exponent boxes.")
    print(f"Largest lower exponent used for any free tail was {counts.largest_lower_exponent}.")
    print("No five-prime multiplier satisfies the equation.")
