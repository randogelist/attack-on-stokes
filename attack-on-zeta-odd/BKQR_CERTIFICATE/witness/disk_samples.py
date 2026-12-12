"""Finite disk comparisons for the BKQRH certificate. Python 3.9+.

Adapted from randogelist/BKQRH, commit 1acc6b9a161278d380286325125d5b377eafda54,
verify_disk.py. The center is (a+ib)/S with radius r/S. The propagated
error uses |a|+|b| as an upper bound on the center modulus.
This tests finite arithmetic. The analytic tail estimates are separate.
"""

from math import factorial
from pathlib import Path
import re

S = 10**36
DEGREE = 12
ZERO = (0, 0, 0)
ONE = (S, 0, 0)
BERNOULLI = [(1, 6), (-1, 30), (1, 42), (-1, 30), (5, 66), (-691, 2730)]


def rat(a, b=1):
    """Enclose a/b by rounding down and paying one unit if inexact."""
    return S * a // b, 0, int((S * a) % b != 0)


def plus(x, y):
    a, b, r = x
    c, d, t = y
    return a + c, b + d, r + t


def neg(x):
    a, b, r = x
    return -a, -b, r


def times(x, y):
    a, b, r = x
    c, d, t = y
    error = (abs(a) + abs(b))*t + (abs(c) + abs(d))*r + r*t
    # Round up the propagated error, plus two units for the center.
    return (a*c - b*d) // S, (a*d + b*c) // S, 3 + error // S


def upper(x):
    """Upper bound for S times the modulus."""
    a, b, r = x
    return abs(a) + abs(b) + r


def log_disk(n):
    value = sum(2*S*(n-1)**k // (k*(n+1)**k) for k in range(1, 800, 2))
    return value, 0, 401


def power_at_center(center, log_n):
    """Enclose n^(-center) by a scaled exponential."""
    z = times(times(center, log_n), rat(-1, 64))
    assert z[2] < S and z[0]**2 + z[1]**2 < (S-z[2])**2
    value = ONE
    for k in range(36, 0, -1):
        value = plus(ONE, times(times(value, z), rat(1, k)))
    value = plus(value, (0, 0, 1))
    for _ in range(6):
        value = times(value, value)
    return value


def scalar(x):
    return [x] + [ZERO] * DEGREE


def scale(x, poly):
    return [times(x, y) for y in poly]


def add(left, right):
    assert len(left) == len(right)
    return [plus(x, y) for x, y in zip(left, right)]


def multiply(left, right):
    """Polynomial product modulo z^(DEGREE+1)."""
    result = scalar(ZERO)
    for j, x in enumerate(left):
        for k, y in enumerate(right[:DEGREE+1-j]):
            result[j+k] = plus(result[j+k], times(x, y))
    return result


def em_at_center(real_hundredths, logs):
    """Taylor coefficients of M(center + z) in DISK.md."""
    center = (real_hundredths*S // 100, 1415*S // 100, 0)
    a, b, radius = plus(center, rat(-1))
    assert radius == 0
    denominator = a*a + b*b
    inv = (S*S*a // denominator, -S*S*b // denominator, 2)
    geometric = [inv]
    for _ in range(DEGREE):
        geometric.append(times(geometric[-1], neg(inv)))
    bracket = add(scalar(rat(1, 2)), scale(rat(16), geometric))

    rising = scalar(ONE)
    for k in range(11):
        rising = multiply(rising, [plus(center, rat(k)), ONE])
        if k % 2 == 0:
            numerator, denom = BERNOULLI[k // 2]
            coeff = rat(numerator, denom * factorial(k+2) * 16**(k+1))
            bracket = add(bracket, scale(coeff, rising))

    total = scalar(ZERO)
    for n, log_n in enumerate(logs, 1):
        poly = [power_at_center(center, log_n)]
        for k in range(1, DEGREE+1):
            poly.append(times(times(poly[-1], neg(log_n)), rat(1, k)))
        total = add(total, poly if n < 16 else multiply(bracket, poly))
    return total


def entries(text, count, denominator):
    values = re.findall(r"⟨(-?\d+), (-?\d+)⟩ : ℂ\) / (\d+)", text)
    assert len(values) == count
    assert all(int(d) == denominator for _, _, d in values)
    return [(int(x) * S // denominator, int(y) * S // denominator, 0)
            for x, y, _ in values]


def main():
    if not __debug__:
        raise SystemExit("Assertions required")
    root = Path(__file__).resolve().parents[1] / "BKQR_CERTIFICATE" / "Spine" / "Strip"
    polynomials = (root / "Polynomial.lean").read_text(encoding="utf-8")
    samples = (root / "DiskSamples.lean").read_text(encoding="utf-8")
    assert 2*15**801*17**2*S < 801*(17**2-15**2)*17**801
    assert 3*S < factorial(37)
    logs = [log_disk(n) for n in range(1, 17)]
    first = em_at_center(67, logs)
    second = add(first, [neg(x) for x in em_at_center(-33, logs)])
    for name, em in (("A", first), ("J", second)):
        block = polynomials.split("private def " + name.lower() + "0 :")[1]
        # Include the initial complex coordinate immediately after the colon.
        q = entries(block.split("def disk" + name + " ")[0], 5, 10**6)
        block = samples.split("def sample" + name + " ")[1].split("| _ => 0")[0]
        target = entries(block, 13, 10**9)
        for n in range(13):
            residual = plus(em[n], neg(q[n] if n < 5 else ZERO))
            diff = plus(residual, neg(target[n]))
            assert 10**9 * upper(diff) < 2 * S, (name, n)
        print(f"{name}, 13 centers within 2 billionths of the enclosed coefficients")
    print("ALL_26_DISK_COMPARISONS_VERIFIED")


if __name__ == "__main__":
    main()
