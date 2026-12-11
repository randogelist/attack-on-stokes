"""Certify a finite hit 0 < min_{5 does not divide a}|5^h zeta(7)-a| < 5^(-h delta).

Place zeta7_finite_witness_replay.py alongside. Run without arguments for the
examples, or supply h delta. All decisions use integers and rational bounds.
"""
import argparse
from fractions import Fraction

from zeta7_finite_witness_replay import euler_interval


def floor(x):
    return x.numerator // x.denominator


def primitive_distance_range(left, right):
    midpoint = (left + right) / 2
    radius = (right - left) / 2
    a = floor(midpoint)
    below = a if a % 5 else a-1
    above = a+1 if (a+1) % 5 else a+2
    nearest = min((below, above), key=lambda k: abs(midpoint-k))
    distance = abs(midpoint-nearest)
    # The allowed lattice has gaps of at most two; its distance is 1-Lipschitz.
    low = max(Fraction(0), distance-radius)
    high = min(Fraction(1), distance+radius)
    prev = nearest-1 if (nearest-1) % 5 else nearest-2
    after = nearest+1 if (nearest+1) % 5 else nearest+2
    if not (prev+nearest < 2*left and 2*right < nearest+after):
        nearest = None
    return low, high, nearest


def trim(mantissa, exponent, precision, upward):
    """Directed rounding of a nonnegative integer times a power of two."""
    shift = max(0, mantissa.bit_length()-precision)
    top = mantissa >> shift
    if upward and top << shift != mantissa:
        top += 1
    return top, exponent+shift


def multiply(x, y, precision, upward):
    return trim(x[0]*y[0], x[1]+y[1], precision, upward)


def directed_power(base, exponent, precision, upward):
    value = (1, 0)
    factor = trim(base, 0, precision, upward)
    while exponent:
        if exponent & 1:
            value = multiply(value, factor, precision, upward)
        exponent >>= 1
        if exponent:
            factor = multiply(factor, factor, precision, upward)
    return value


def order(x, y):
    """Compare positive dyadics without creating an integer of exponential size."""
    xlen, ylen = x[0].bit_length()+x[1], y[0].bit_length()+y[1]
    if xlen != ylen:
        return (xlen > ylen)-(xlen < ylen)
    common = min(x[1], y[1])
    a, b = x[0] << (x[1]-common), y[0] << (y[1]-common)
    return (a > b)-(a < b)


def compare(distance, hp, q, max_bits):
    """Sign of distance^q * 5^hp - 1, or None if strict comparison is undecided."""
    a, b = distance.numerator, distance.denominator
    if not a:
        return -1
    if q*max(a.bit_length(), b.bit_length()) + 3*hp <= 65536:
        lhs, rhs = a**q * 5**hp, b**q
        return (lhs>rhs)-(lhs<rhs)
    # Fixed-precision directed products keep huge exponents in binary. The
    # lower numerator vs upper denominator proves >, and the reverse proves <.
    bits = min(max_bits, max(64, hp.bit_length()+16, q.bit_length()+16))
    while True:
        for upward in (False, True):
            lhs = multiply(directed_power(a, q, bits, upward),
                           directed_power(5, hp, bits, upward), bits, upward)
            rhs = directed_power(b, q, bits, not upward)
            sign = order(lhs, rhs)
            if (not upward and sign > 0) or (upward and sign < 0):
                return sign
        if bits == max_bits:
            return None
        bits = min(2*bits, max_bits)


def certify(h, delta, max_terms=8192, max_bits=2048):
    if min(h, delta, max_terms, max_bits) <= 0:
        raise ValueError("h, delta and budgets must be positive")
    hp, q = h*delta.numerator, delta.denominator
    terms, scale = min(16, max_terms), 5**h
    while True:
        left, right = euler_interval(terms)
        low, high, nearest = primitive_distance_range(scale*left, scale*right)
        if low > 0 and compare(high, hp, q, max_bits) == -1:
            return "HIT", terms, low, high, nearest
        if compare(low, hp, q, max_bits) == 1:
            return "MISS", terms, low, high, nearest
        if terms == max_terms:
            return "UNRESOLVED", terms, low, high, nearest
        terms = min(max_terms, 2*terms)


def fixed_remainder_test(h, delta, max_terms, max_bits):
    """Test the sufficient centered-remainder condition at the prescribed N(h)."""
    n = -floor(-3*(1+delta)*h/2) + 4
    if n > max_terms:
        return n, "UNRESOLVED (term budget)"
    partial = Fraction(0)
    harmonic = Fraction(0)
    coefficient = Fraction(1, 2)
    for k in range(1, n+1):
        increment = Fraction(1, k**4)
        partial += coefficient * (increment + 5*harmonic)
        harmonic += increment
        coefficient *= Fraction(-k**3, 2*(k+1)**2*(2*k+1))
    p, q = (Fraction(5, 2)*partial).as_integer_ratio()
    modulus = 5*q
    residue = (pow(5, h, modulus)*p) % modulus
    gaps = [(residue-j*q) % modulus for j in range(1, 5)]
    minimum = min(min(gap, modulus-gap) for gap in gaps)
    comparison = compare(Fraction(2*minimum, q), h*delta.numerator,
                         delta.denominator, max_bits)
    if comparison is None:
        return n, "UNRESOLVED (comparison budget)"
    if comparison > 0:
        return n, "SUFFICIENT TEST NOT MET"
    # If the uncertainty crosses zero, the cofinal upper test still passes;
    # strict positivity at this one height requires a separate check.
    positive = (minimum << (2*n)) > 20 * 5**h * q
    return n, "POSITIVE HIT" if positive else "UPPER TEST PASSED (positivity unresolved)"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("h", nargs="?", type=int)
    parser.add_argument("delta", nargs="?", type=Fraction)
    parser.add_argument("--max-terms", type=int, default=8192)
    parser.add_argument("--fixed-remainder", action="store_true",
                        help="test the sufficient Borwein–Bradley remainder inequality")
    parser.add_argument("--max-comparison-bits", type=int, default=2048)
    args = parser.parse_args()
    if (args.h is None) != (args.delta is None):
        parser.error("supply both h and delta, or neither to run the examples")
    cases = ([(3,Fraction(1,2)), (3,Fraction(3,5)), (1,Fraction(1,2)),
              (2,Fraction(3,5)), (303,Fraction(1,100))] if args.h is None
             else [(args.h,args.delta)])
    if min(args.max_terms, args.max_comparison_bits) < 1 or any(h<1 or d<=0 for h,d in cases):
        parser.error("h, delta and budgets must be positive")
    for h, delta in cases:
        if args.fixed_remainder:
            n, outcome = fixed_remainder_test(h, delta, args.max_terms, args.max_comparison_bits)
            print(f"h={h} delta={delta} N={n}: {outcome}")
            continue
        result, terms, a, b, nearest = certify(h, delta, args.max_terms, args.max_comparison_bits)
        low, high = floor(1000*a), -floor(-1000*b)
        residue = "undetermined" if nearest is None else str(nearest % 5)
        print(f"h={h} delta={delta} {result} terms={terms} "
              f"rho in [{low}/1000,{high}/1000] nearest allowed mod 5={residue}")
        if h == 1 and delta == Fraction(1,2) and result == "MISS":
            left, right = euler_interval(terms)
            # The ordinary nearest integer is 5, which the reduced test excludes.
            l, u = 5*left-5, 5*right-5
            if not (0 < l <= u < Fraction(1,2) and 5*u*u < 1):
                raise ArithmeticError("ordinary-distance comparison failed")
            print("  ordinary distance to 5: HIT; numerator 5 is excluded")



if __name__ == "__main__":
    main()
