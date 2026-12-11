"""Verify the low-prime contribution for the nine-endpoint zeta(7) minor.

The integer rectangle bounds below implement Davidson (2.28)-(2.31)
at M/80 < p <= M. The MZ-14 clearing exponent eight covers p <= M/80.
Endpoints and costs use units of 1/SCALE. Only the final integral needs
units of 1/SCALE**2.
"""

from collections import Counter
from fractions import Fraction


SCALE = 40000
CUTOFF = SCALE // 80
RANK = 39 * SCALE // 40
UPPER_FACTORIAL = 39 * SCALE // 20
PRIME_STEP = 4
RESIDUE_STEP = 10
CLEARING_FLOOR = -8 * RANK


def residue_boxes(low, high):
    """Combine widths of residue cells with the same capacity and valuation."""
    widths = Counter()
    for left in range(0, high // 2, RESIDUE_STEP):
        right = min(left + RESIDUE_STEP, high // 2)
        def count_lower(radius):
            return 1 + (radius + left) // high + (radius - right) // high

        def count_upper(radius):
            return 1 + (radius + right) // low + (radius - left) // low

        capacity = 4 * count_upper(SCALE // 2)
        shell_gain = max(0, count_lower(SCALE) - count_upper(99 * SCALE // 100))
        valuation = 4 * (SCALE // high) + 5 * shell_gain - capacity
        widths[capacity, valuation] += right - left
    return widths


def certificate_price(widths, price):
    """Return the lower bound before the two factorial charges."""
    cost = price * RANK
    for (capacity, valuation), width in widths.items():
        linear = price - valuation + 5
        # The maximum of j*(linear-j) occurs at an endpoint or nearest integer.
        first = max(0, min(capacity, linear // 2))
        second = min(capacity, first + 1)
        penalty = max(first * (linear-first), second * (linear-second))
        cost -= width * penalty
    return cost


def cell_bound(low, high):
    widths = residue_boxes(low, high)
    # Each tested price gives a lower bound. Concavity finds a best price here.
    left, right = -16, 320
    while left < right:
        middle = (left + right) // 2
        if certificate_price(widths, middle) < certificate_price(widths, middle + 1):
            left = middle + 1
        else:
            right = middle
    levels = UPPER_FACTORIAL // low
    charge = UPPER_FACTORIAL * levels - low * levels * (levels + 1) // 2
    return max(CLEARING_FLOOR, certificate_price(widths, left) - charge)


def main():
    total = CLEARING_FLOOR * CUTOFF
    improved = 0
    for low in range(CUTOFF, SCALE, PRIME_STEP):
        bound = cell_bound(low, low + PRIME_STEP)
        total += PRIME_STEP * bound
        improved += bound > CLEARING_FLOOR
    low_rate = Fraction(total, SCALE**2)
    if low_rate != Fraction(-552297451, 100000000) or improved != 9863:
        raise ArithmeticError("Unexpected low-prime certificate value")
    combined = low_rate - Fraction(404481, 160000)
    if combined != Fraction(-201274519, 25000000):
        raise ArithmeticError("Unexpected full lower rate")
    print(f"Prime cells: {(SCALE-CUTOFF)//PRIME_STEP} ({improved} improved)")
    print(f"Low-prime lower rate: {low_rate}")
    print(f"Combined lower rate: {combined}")


if __name__ == "__main__":
    main()
