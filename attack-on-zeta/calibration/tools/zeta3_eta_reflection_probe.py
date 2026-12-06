"""Finite exact arithmetic for negative evaluation of the existing annihilator.

No zeta value, irrationality result, Lean execution, or floating-point
linear solve is used. Decimal summaries, where printed, display fractions.
"""

from fractions import Fraction as F
from math import gcd, lcm
import json

from zeta3_square_energy_probe import actual_coefficients


def chebyshev_three(n):
    a, b = 1, 3
    for _ in range(n):
        a, b = b, 6 * b - a
    return a


def reflected_data(n):
    c = actual_coefficients(n)
    common = lcm(*(x.denominator for x in c))
    a = [int(x * common) for x in c]
    assert gcd(*a) == 1
    value_minus_one = sum((-1) ** i * a[i] for i in range(n + 1))
    assert value_minus_one != 0
    if value_minus_one < 0:
        a = [-x for x in a]
        value_minus_one = -value_minus_one
    m = value_minus_one
    ell = lcm(*range(1, n + 1)) if n else 1
    alt_h = [F(0)]
    for k in range(1, n + 1):
        alt_h.append(alt_h[-1] + F((-1) ** (k - 1), k ** 3))
    raw = sum((-1) ** i * a[i] * alt_h[i] for i in range(n + 1))
    b = ell ** 3 * raw
    assert b.denominator == 1
    b = b.numerator
    direct_den = 3 * ell ** 3 * m
    approx = F(4 * b, direct_den)
    norm = sum(F(a[i] * a[j], (i + j + 1) ** 3)
               for i in range(n + 1) for j in range(n + 1))
    assert norm > 0
    # Verify the polynomial quotient and orthogonality identity exactly.
    q = [0] * n
    if n:
        q[-1] = a[-1]
        for k in range(n - 1, 0, -1):
            q[k - 1] = a[k] - q[k]
        assert a[0] - q[0] == m
        assert sum(F(a[i] * q[j], (i + j + 1) ** 3)
                   for i in range(n + 1) for j in range(n)) == 0
        assert sum(F(q[j], (j + 1) ** 3) for j in range(n)) == -raw
    error_lower = F(2, 3) * norm / m ** 2
    error_upper = F(4, 3) * norm / m ** 2
    t = chebyshev_three(n)
    result = {
        "n": n,
        "primitive_at_minus_one": str(m),
        "reduced_numerator": str(approx.numerator),
        "reduced_denominator": str(approx.denominator),
        "direct_denominator": str(direct_den),
        "direct_to_reduced": direct_den // approx.denominator,
        "denominator_bits": approx.denominator.bit_length(),
        "q_times_error_lower": str(approx.denominator * error_lower),
        "q_times_error_upper": str(approx.denominator * error_upper),
        "q_times_error_lower_display": float(approx.denominator * error_lower),
        "q_times_error_upper_display": float(approx.denominator * error_upper),
        "chebyshev_direct_form_upper": str(F(4 * ell ** 3 * m, t * t)),
    }
    return result


if __name__ == "__main__":
    for n in range(1, 11):
        print(json.dumps(reflected_data(n)), flush=True)
