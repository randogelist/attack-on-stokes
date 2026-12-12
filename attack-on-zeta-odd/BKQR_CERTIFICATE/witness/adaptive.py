"""Finite BKQRH check for the shared witness (2!, 541). Python 3.9+."""

from fractions import Fraction as Q
from math import factorial, isqrt

LEVEL = 2
X = 541


def is_prime(p):
    return p >= 2 and all(p % n for n in range(2, isqrt(p) + 1))


def weight(g, p):
    b = p - 1
    v = 0
    while b % g == 0:
        v += 1
        b //= g
    return 1 - Q(1, g ** (5 * v))


def check(k, expected_count, expected_floor):
    g = 2 * k + 1
    modulus = factorial(LEVEL)
    rows = []
    harmonic = Q(1)
    for p in range(2, X + 1):
        if (p - 1) % modulus == 0 and is_prime(p):
            w = weight(g, p)
            if w:
                phase = (p ** (3 * k - 1) * (p - 1) * harmonic) % 1
                rows.append((w, phase))
        harmonic += Q(1, p**g)
    mass = sum(w for w, _ in rows)
    if mass <= 0 or len(rows) != expected_count:
        raise ValueError(f"order {g} failed the mass or prime count check")

    # The kernel is one on the diagonal. Count both orientations off it.
    total = sum(w * w for w, _ in rows)
    for i, (w, u) in enumerate(rows):
        for v, t in rows[:i]:
            d = abs(u - t)
            total += 2 * w * v * (1 - 2 * min(d, 1 - d))
    value = total / mass**2
    floor = value.numerator * 10**9 // value.denominator
    if not (Q(7, 16) < value < Q(9, 16)) or floor != expected_floor:
        raise ValueError(f"order {g} failed the exact interval check")
    print(f"order {g}, {len(rows)} positive weights, floor(10^9 average) = {floor}")


if __name__ == "__main__":
    check(2, 24, 561568186)
    check(3, 15, 512794645)
    print("BOTH_FINITE_HITS_VERIFIED")
