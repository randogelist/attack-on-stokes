"""Exact integer replay of two finite arithmetic witnesses for the actual zeta(7).

The short witness is the Check_7(9,W_9) linear form. The large witness uses
an independent Euler-eta enclosure and the Farey neighbors of its midpoint.
Only the standard library is needed. No stored zeta digits are required.
"""
from fractions import Fraction


def adjacent_fractions(x, bound):
    """Bracket x by neighbors at order bound, using convergents of x."""
    n, d = x.numerator, x.denominator
    old_p, old_q = 0, 1
    p, q = 1, 0
    while d:
        a, rem = divmod(n, d)
        next_q = old_q + a*q
        if next_q > bound:
            step = (bound - old_q) // q
            other = Fraction(old_p + step*p, old_q + step*q)
            return sorted((Fraction(p,q), other))
        old_p, p = p, old_p + a*p
        old_q, q = q, next_q
        n, d = d, rem
    raise ArithmeticError("Midpoint has a denominator inside the budget")


def euler_interval(terms):
    """Bracket eta(7) by a signed binomial sum, then scale it by 64/63."""
    extra = 1 << 64
    weight = 1 << terms
    binomial = 1
    total = 0
    for i in range(terms):
        weight -= binomial
        signed = weight if i % 2 == 0 else -weight
        total += (signed*extra) // ((i+1)**7)
        binomial = binomial*(terms-i) // (i+1)
    # eta tail is between zero and 2^-terms. Each signed floor loses <1.
    scale = 63 * (1 << terms) * extra
    return Fraction(64*total, scale), Fraction(64*(total + terms + extra), scale)


def main():
    lo, hi = euler_interval(34000)
    short_upper = Fraction(614142226069487,315085140219957849)
    if not 0 < 120*lo-121 < 120*hi-121 < short_upper < Fraction(1,513):
        raise ArithmeticError("Short primitive form bound failed")

    bound = 10**5017
    left, right = adjacent_fractions((lo+hi)/2, bound)
    a, b = left.numerator, left.denominator
    c, d = right.numerator, right.denominator
    if not (b <= bound and d <= bound and b*c-a*d == 1 and b+d > bound):
        raise ArithmeticError("Invalid Farey neighbor certificate")
    if not left < lo < hi < right:
        raise ArithmeticError("Enclosure leaves the Farey interval")
    # As a separate small linear form, the lower neighbor has a controlled error.
    if not 0 < b*lo-a < b*hi-a < Fraction(39,100*bound):
        raise ArithmeticError("Large primitive form bound failed")

    print("0 < 120*zeta(7)-121 < 614142226069487/315085140219957849 < 1/513")
    print("All reduced denominators through 10^5017 excluded for zeta(7)")
    print("Lower Farey neighbor a/b: 0 < b*zeta(7)-a < (39/100)*10^-5017")


if __name__ == "__main__":
    main()
