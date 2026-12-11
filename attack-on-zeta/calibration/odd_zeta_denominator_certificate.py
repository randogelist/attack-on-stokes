#!/usr/bin/env python3
"""Exclude reduced rational denominators <= 10**120 for every odd zeta(s), s>=3.

Run with Python 3.8+ using only its standard library:
    python odd_zeta_denominator_certificate.py

The proof uses integer arithmetic and fractions throughout. No zeta table,
floating-point calculation, network access, or external theorem prover is used.
The output is a finite denominator exclusion. It does not prove irrationality.

Euler enclosure. Put a_n=(n+1)^(-s) and
    c_k = sum_{n=0}^k (-1)^n binom(k,n) a_n.
Using a_n = integral_0^infty t^(s-1)exp(-(n+1)t) dt / (s-1)! gives
c_k as the expectation of (1-exp(-t))^k against the gamma(s,1) law.
Thus 0 <= c_k <= 1. Summing the geometric series inside the integral gives
eta(s) = sum_{k>=0} 2^(-k-1)c_k = (1-2^(1-s))zeta(s).
The tail after k=J-1 has size at most 2^(-J). In the finite sum, a_n
has signed weight (-1)^n w_n/2^J, w_n = sum_{i=n+1}^J binom(J,i).
This weight identity follows from Pascal's rule, or from the recurrence
w_{J+1,n}=2w_{J,n}+binom(J,n) with zero initial row J=0.

Rational exclusion. For an interval [lo,hi], the distance from its midpoint
to the closest rational of denominator <=D exceeds its half-width if and
only if the interval is free of such rationals. Fraction.limit_denominator
finds a nearest rational. A separately checked Farey bracket certifies the
exclusion directly: between a/b<c/d of determinant bc-ad=1, every strictly
intermediate rational has denominator >=b+d. If b+d>D and the entire
enclosure is strictly between the two, the exclusion follows.

Tail in s. For all s>1,
    0 < zeta(s)-1 <= 2^(-s) + integral_2^infty x^(-s)dx
                   = 2^(-s)(1+2/(s-1)).
The right side decreases with s. As soon as it is <1/D, zeta(s) lies
strictly between 1 and 1+1/D, excluding all denominators <=D.
"""

from fractions import Fraction


DENOMINATOR_BOUND = 10**120
EULER_TERMS = 900
ROUNDING_BITS = 64


def signed_euler_weights(terms, bits):
    """Return (-1)^n 2^bits sum_{i>n} binom(terms,i), for 0<=n<terms."""
    weight = 1 << terms
    binomial = 1
    result = []
    for n in range(terms):
        weight -= binomial
        signed = weight if n % 2 == 0 else -weight
        result.append(signed << bits)
        binomial = binomial * (terms - n) // (n + 1)
    if weight != 1 or binomial != 1:
        raise ArithmeticError("Invalid final binomial weight")
    return result


def zeta_interval(s, weights):
    terms = len(weights)
    floor_sum = sum(weight // (n + 1)**s for n, weight in enumerate(weights))
    # Each signed floor underestimates by <1. The eta-tail adds <=2^bits
    # in units of 2^(-terms-bits). The rational zeta/eta ratio is positive.
    scale = 1 << (terms + ROUNDING_BITS)
    adjustment = Fraction(1 << (s - 1), (1 << (s - 1)) - 1)
    lo = Fraction(floor_sum, scale) * adjustment
    hi = Fraction(floor_sum + terms + (1 << ROUNDING_BITS), scale) * adjustment
    return lo, hi


def farey_neighbor(value, direction, bound):
    """Immediate neighbor in the rationals of denominator <= bound, on R."""
    p, q = value.numerator, value.denominator
    if q == 1:
        neighbor_den = bound
    else:
        # q*neighbor_num - p*neighbor_den = direction (+1 for right).
        residue = (-direction * pow(p, -1, q)) % q
        neighbor_den = bound - ((bound - residue) % q)
    neighbor_num, remainder = divmod(p * neighbor_den + direction, q)
    if remainder or neighbor_den <= 0:
        raise ArithmeticError("Invalid Farey neighbor")
    return Fraction(neighbor_num, neighbor_den)


def certify_interval(lo, hi, bound):
    if not lo < hi:
        raise ArithmeticError("Invalid enclosure")
    midpoint = (lo + hi) / 2
    nearest = midpoint.limit_denominator(bound)
    margin = abs(midpoint - nearest) - (hi - lo) / 2
    if margin <= 0:
        raise ArithmeticError("Bounded-denominator rational inside the enclosure")
    left = farey_neighbor(nearest, -1, bound)
    right = farey_neighbor(nearest, 1, bound)
    # Independently certify the nearest-point property and thus the margin.
    if not left + nearest <= 2 * midpoint <= nearest + right:
        raise ArithmeticError("The chosen rational is not nearest the midpoint")
    lower, upper = (nearest, right) if nearest < midpoint else (left, nearest)
    a, b = lower.numerator, lower.denominator
    c, d = upper.numerator, upper.denominator
    if not (b <= bound and d <= bound and b * c - a * d == 1 and b + d > bound):
        raise ArithmeticError("Invalid Farey adjacency certificate")
    if not lower < lo < hi < upper:
        raise ArithmeticError("Interval does not fit strictly between Farey neighbors")
    return margin, lower, upper


def decimal_bracket(value, decimal_places):
    """Consecutive integer multiples of 10^(-decimal_places) enclosing value."""
    unit = 10**decimal_places
    lower, remainder = divmod(value.numerator * unit, value.denominator)
    return lower, lower + (remainder != 0)


def main():
    bound = DENOMINATOR_BOUND
    weights = signed_euler_weights(EULER_TERMS, ROUNDING_BITS)
    minimum_margin = None
    minimum_weight = None
    zeta7 = None
    s = 3
    while bound * (s + 1) >= (s - 1) * (1 << s):
        lo, hi = zeta_interval(s, weights)
        margin, lower, upper = certify_interval(lo, hi, bound)
        if minimum_margin is None or margin < minimum_margin:
            minimum_margin, minimum_weight = margin, s
        if s == 7:
            zeta7 = margin, lower, upper
        s += 2
    print("Denominator bound D = 10^120")
    print(f"Euler terms = {EULER_TERMS}, additional rounding bits = {ROUNDING_BITS}")
    print(f"Exact Farey checks: odd s=3 through {s-2} ({(s-3)//2} weights)")
    print(f"Decreasing tail bound applies for every odd s >= {s}")
    if minimum_margin is None or zeta7 is None:
        raise ArithmeticError("Expected finite checks were not performed")
    places = 255
    low, high = decimal_bracket(minimum_margin, places)
    print(f"Finite-range minimum interval-to-rational margin occurs at s={minimum_weight}")
    print(f"  {low} * 10^(-{places}) <= margin <= {high} * 10^(-{places})")
    margin, lower, upper = zeta7
    low, high = decimal_bracket(margin, places)
    print(f"zeta(7) margin: [{low}, {high}] * 10^(-{places})")
    print(f"Strict Farey bracket for zeta(7):\n  {lower}\n  {upper}")
    print("PASS: every odd zeta(s), s>=3, excludes all reduced denominators <=D.")


if __name__ == "__main__":
    main()
