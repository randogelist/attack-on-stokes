"""Certify a finite base-5 run count for zeta(7) using only integer arithmetic.

Place next to zeta7_finite_witness_replay.py and run python3 zeta7_base5_prefix.py.
Positions start at 1 for the first digit after the radix point.
"""
from itertools import groupby

from zeta7_finite_witness_replay import euler_interval


def main():
    terms, length = 34000, 14000
    lower, upper = euler_interval(terms)
    scale = 5**length
    left = lower.numerator * scale // lower.denominator
    right = upper.numerator * scale // upper.denominator
    if left != right:
        raise ArithmeticError("Euler endpoints do not certify the requested prefix")
    integer, fraction = divmod(left, scale)
    if integer != 1:
        raise ArithmeticError("Unexpected integer part")
    digits = [0] * length
    for i in reversed(range(length)):
        fraction, digits[i] = divmod(fraction, 5)
    if fraction:
        raise ArithmeticError("Digit extraction overflow")

    runs = []
    position = 1
    for digit, group in groupby(digits):
        count = sum(1 for _ in group)
        runs.append((count, digit, position, position + count - 1))
        position += count
    changes = sum(a != b for a, b in zip(digits, digits[1:]))
    if position != length + 1 or changes != len(runs) - 1:
        raise ArithmeticError("Run partition failed")
    print(f"Certified {length} fractional base-5 digits from {terms} Euler terms")
    print(f"Changes among {length-1} adjacent pairs: {changes}")
    for label, subset in (("all", runs), ("0", [r for r in runs if r[1] == 0]),
                          ("4", [r for r in runs if r[1] == 4])):
        longest = max(r[0] for r in subset)
        locations = [(d, a, b) for n, d, a, b in subset if n == longest]
        print(f"Longest ({label}): {longest}; (digit, first, last) = {locations}")


if __name__ == "__main__":
    main()
