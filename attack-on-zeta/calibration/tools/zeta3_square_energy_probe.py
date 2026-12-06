"""Exact rational probes for the finite zeta(3) square-energy bounds.

This script contains no Lean invocation and does not evaluate zeta(3).
It solves only finite rational linear equations and quadratic forms.
"""

from fractions import Fraction as F
from math import factorial
import json


def actual_coefficients(n):
    a = [[F(1) for _ in range(n + 1)] + [F(1)]]
    a += [[F(1, (i + j + 1) ** 3) for i in range(n + 1)] + [F(0)]
          for j in range(n)]
    for k in range(n + 1):
        pivot = next(r for r in range(k, n + 1) if a[r][k])
        a[k], a[pivot] = a[pivot], a[k]
        t = a[k][k]
        a[k] = [v / t for v in a[k]]
        for r in range(n + 1):
            if r == k or not a[r][k]:
                continue
            t = a[r][k]
            a[r] = [x - t * y for x, y in zip(a[r], a[k])]
    c = [row[-1] for row in a]
    assert sum(c) == 1
    for j in range(n):
        assert sum(c[i] / (i + j + 1) ** 3 for i in range(n + 1)) == 0
    return c


def beta_coefficients(n):
    level = F(1, ((n + 1) * (n + 2)) ** 2)
    d = [2 * level * (-1) ** (n - i) *
         F(factorial(n + i + 2), factorial(i) ** 2 * factorial(n - i))
         for i in range(n + 1)]
    assert sum(d) == 1
    for j in range(n + 1):
        assert sum(d[i] / (2 * (i + j + 1) * (i + j + 2))
                   for i in range(n + 1)) == level
    return d


def qpower(u, shift, power):
    return sum(u[i] * u[j] / (i + j + shift) ** power
               for i in range(len(u)) for j in range(len(u)))


def half_square(u, shift):
    return qpower(u, shift, 2) / 2


def row(n):
    c = actual_coefficients(n)
    d = beta_coefficients(n - 1)
    lower_old = F(1, ((n + 1) * (n + 2)) ** 2)
    upper_old = F(1, (n * (n + 1)) ** 2)
    lower_square = half_square(c, 1)
    upper_square = half_square(d, 2)
    assert lower_old < lower_square < upper_square < upper_old
    a = n * (n + 1)
    upper_formula = F(3 * n * n + n - 1, 3 * n ** 3 * (n + 1) ** 3)
    retained_gap = sum(d[i] * d[j] /
                       (2 * (i + j + 2) * (i + j + 3) * (i + j + 4))
                       for i in range(n) for j in range(n))
    gap_formula = F(a - 1, 2 * a ** 3 * (2 * n + 1))
    further_upper = F(a * (12 * n - 5) + 1, 6 * a ** 3 * (2 * n + 1))
    assert upper_square == upper_formula
    assert retained_gap == gap_formula
    assert upper_square - retained_gap == further_upper
    old_width = upper_old - lower_old
    square_width = upper_square - lower_square
    assert F(1, 48 * n ** 5) < square_width < F(4, n ** 5)
    assert retained_gap < square_width
    result = {
        "n": n,
        "upper_square_exact": str(upper_square),
        "retained_gap_exact": str(retained_gap),
        "further_upper_exact": str(further_upper),
        "exact_formula_checks": True,
        "square_over_old": float(square_width / old_width),
        "n5_old_width": float(n ** 5 * old_width),
        "n5_square_width": float(n ** 5 * square_width),
        "n6_square_width": float(n ** 6 * square_width),
        "lower_gap_fraction": float((lower_square - lower_old) / old_width),
        "upper_gap_fraction": float((upper_old - upper_square) / old_width),
        "c_height_bits": max(max(abs(x.numerator).bit_length(),
                                 x.denominator.bit_length()) for x in c),
    }
    if n <= 3:
        result.update(
            c=[str(x) for x in c],
            lower_square=str(lower_square),
            upper_square=str(upper_square),
            square_width=str(square_width),
        )
    return result


if __name__ == "__main__":
    for n in [1, 2, 3, 4, 6, 8, 12, 16, 24]:
        print(json.dumps(row(n)), flush=True)
