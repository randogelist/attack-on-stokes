"""Reproduce the two-order prime-pair examples with integers. Python 3.9+."""

from math import factorial, isqrt, lcm

# Factorial level, inclusive cutoff, then (positive weights, floor(10^9 average)).
EXAMPLES = (
    (2, 541, (24, 561568186), (15, 512794645)),
    (3, 1597, (28, 505384769), (20, 559050110)),
    (4, 6217, (20, 508526440), (14, 560089568)),
)


def is_prime(p):
    return p >= 2 and all(p % n for n in range(2, isqrt(p) + 1))


def weight_denominator(g, p):
    b = p - 1
    v = 0
    while b % g == 0:
        v += 1
        b //= g
    return g ** (5 * v)


def check(k, level, cutoff, expected):
    g = 2 * k + 1
    modulus = factorial(level)
    # A prime of zero weight contributes nothing to either sum.
    primes = [p for p in range(1 + modulus, cutoff + 1, modulus)
              if (p - 1) % g == 0 and is_prime(p)]
    if not primes:
        raise ValueError(f"order {g} failed the mass check")
    weights = [weight_denominator(g, p) for p in primes]
    scale = max(weights)  # all are powers of the same base
    common = lcm(*range(1, primes[-1]))
    grid = common**g
    rows = []
    m, harmonic = 1, 0
    for p, d in zip(primes, weights):
        while m < p:
            harmonic += (common // m)**g
            m += 1
        phase = p ** (3 * k - 1) * (p - 1) * harmonic % grid
        rows.append((scale - scale // d, phase))

    # The normalized linear kernel is 1 minus twice the weighted
    # distance. Each off-diagonal pair occurs in both orientations.
    gap_sum = 0
    for i, (w, u) in enumerate(rows):
        for v, t in rows[:i]:
            gap = abs(u - t)
            gap_sum += w * v * min(gap, grid - gap)
    den = sum(w for w, _ in rows)**2 * grid
    num = den - 4 * gap_sum
    if not (den > 0 and 7 * den < 16 * num < 9 * den):
        raise ValueError(f"order {g} failed the exact interval check")
    floor = num * 10**9 // den
    if (len(rows), floor) != expected:
        raise ValueError(f"order {g} failed the example readback")
    print(f"{level}! X={cutoff}, order {g}, {len(rows)} weights, floor(10^9 average)={floor}")


if __name__ == "__main__":
    for j, x, order_five, order_seven in EXAMPLES:
        check(2, j, x, order_five)
        check(3, j, x, order_seven)
    print("ALL_SIX_FINITE_HITS_VERIFIED")
