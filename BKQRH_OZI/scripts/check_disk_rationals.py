"""Integer cross-check of the finite inequalities in DiskAlgebraic.lean.

A Ball represents the complex center (a+bi)/S with Euclidean error at
most r/S. No transcendental evaluations or external packages are used.
The second pass uses the looser rounding bounds of the Lean checker.
Neither pass constructs a Lean proof.
"""
from functools import lru_cache
from math import comb, factorial, isqrt
from pathlib import Path
import re

S = 10**40
LEAN_BOUNDS = False
SPINE = Path(__file__).resolve().parents[1] / "BKQRH_ODD_ZETA_IRRATIONALITY" / "Spine"


class Ball:
    def __init__(self, a, b=0, r=0):
        self.a, self.b, self.r = a, b, r

    def size(self):
        if LEAN_BOUNDS:
            return abs(self.a) + abs(self.b)
        return isqrt(self.a**2 + self.b**2) + 1

    def __add__(self, other):
        return Ball(self.a + other.a, self.b + other.b, self.r + other.r)

    def __neg__(self):
        return Ball(-self.a, -self.b, self.r)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        a, b, c, d = self.a, self.b, other.a, other.b
        e = self.size()*other.r + other.size()*self.r + self.r*other.r
        # Two units for the center's two coordinates, one for the radius.
        return Ball((a*c-b*d)//S, (a*d+b*c)//S, e//S + 3)

    def __pow__(self, n):
        if n < 0:
            raise ValueError("nonnegative powers only")
        result = ONE
        if LEAN_BOUNDS:
            for _ in range(n):
                result = result * self
            return result
        base = self
        while n:
            if n % 2:
                result = result * base
            n //= 2
            base = base * base
        return result


def q(a, d=1, b=0):
    if d <= 0:
        raise ValueError("denominator must be positive")
    radius = 2 if LEAN_BOUNDS else int(bool(a*S % d)) + int(bool(b*S % d))
    return Ball(a*S//d, b*S//d, radius)


ZERO, ONE = q(0), q(1)
EVEN = [(1, 6), (-1, 30), (1, 42), (-1, 30), (5, 66), (-691, 2730)]


@lru_cache(None)
def log_block(n, d):
    x = q(n-d, n+d)
    return q(2) * sum((x**(2*i+1) * q(1, 2*i+1) for i in range(40)), ZERO)


@lru_cache(None)
def log_approx(k):
    shift = 0 if k <= 2 else 1 if k <= 4 else 2 if k <= 8 else 3
    return log_block(k, 2**shift) + q(shift) * log_block(2, 1)


def coefficients(real_part):
    a = q(real_part, 100, 1415)
    b = real_part - 100
    inv = q(100*b, b*b+1415**2, -141500)

    @lru_cache(None)
    def power(k):
        x = -a * log_approx(k) * q(1, 64)
        return sum((x**m * q(1, factorial(m)) for m in range(37)), ZERO)**64

    @lru_cache(None)
    def rise(r, n):
        if n > r:
            return ZERO
        if r == 0:
            return ONE if n == 0 else ZERO
        return ((a + q(r-1)) * rise(r-1, n)
                + (q(n) * rise(r-1, n-1) if n else ZERO))

    @lru_cache(None)
    def bracket(n):
        ans = q(1, 2) if n == 0 else ZERO
        ans += q(16 * (-1)**n * factorial(n)) * inv**(n+1)
        for j, (num, den) in enumerate(EVEN, 1):
            ans += q(num, den * factorial(2*j) * 16**(2*j-1)) * rise(2*j-1, n)
        return ans

    def term(k, i):
        return (-log_approx(k))**i * power(k)

    def coeff(n):
        head = sum((term(k, n) for k in range(1, 16)), ZERO)
        tail = sum((q(comb(n, i)) * term(16, i) * bracket(n-i)
                    for i in range(n+1)), ZERO)
        return q(1, factorial(n)) * (head + tail)

    return [coeff(n) for n in range(13)]


def read_table(filename, scale, size):
    source = (SPINE / filename).read_text(encoding="utf-8")
    rows = re.findall(r"⟨(-?\d+), (-?\d+)⟩ : ℂ\) / " + str(scale) + r"\b", source)
    if len(rows) != size:
        raise ValueError("unexpected table in " + filename)
    return [q(int(x), scale, int(y)) for x, y in rows]


def check(lean_bounds):
    global LEAN_BOUNDS
    LEAN_BOUNDS = lean_bounds
    log_block.cache_clear()
    log_approx.cache_clear()
    print("Lean rounding bounds" if lean_bounds else "Euclidean rounding bounds")
    samples = read_table("DiskSamples.lean", 10**9, 26)
    quartics = read_table("DiskQuartic.lean", 10**6, 10)
    first, shifted = coefficients(67), coefficients(-33)
    for row, name in enumerate(("A", "J")):
        top = 0
        for n in range(13):
            v = first[n] if row == 0 else first[n] - shifted[n]
            if n < 5:
                v -= quartics[5*row+n]
            delta = v - samples[13*row+n]
            error = delta.size() + delta.r
            if error * 2000000 > S:
                raise ArithmeticError(f"unresolved inequality {name}[{n}]")
            top = max(top, error)
        print(name, "13/13 enclosed, maximum absolute error <=", top*10**12//S+1,
              "times 10^-12")


if __name__ == "__main__":
    check(False)
    check(True)
