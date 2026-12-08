#!/usr/bin/env python3
"""Finite arithmetic regression for the N01 recurrence, not Lean evidence."""
from fractions import Fraction
from itertools import product


def scaled(p, a, b, k):
    if not p:
        return 0
    return p[0] * b**k + a * scaled(p[1:], a, b, max(k-1, 0))


def horner(p, x):
    result = Fraction(0)
    for c in reversed(p):
        result = c + x * result
    return result


def main():
    identities = floors = 0
    for length in range(5):
        for p in product(range(-2, 3), repeat=length):
            for a in range(-4, 5):
                for b in (-4, -3, -2, -1, 1, 2, 3, 4):
                    for k in range(max(length-1, 0), max(length-1, 0)+3):
                        v = horner(p, Fraction(a, b))
                        z = scaled(p, a, b, k)
                        if v*b**k != z:
                            raise ValueError(f"denominator mismatch: {p,a,b,k}")
                        identities += 1
                        if b > 0 and v:
                            if abs(v)*b**k < 1:
                                raise ValueError(f"floor violation: {p,a,b,k}")
                            floors += 1
    print(f"ARITHMETIC_REGRESSION_PASS: {identities} identities, {floors} floors; LEAN_NOT_RUN")


if __name__ == "__main__":
    main()
