"""Integer sanity checks for Quartic.md. Standard library only, Python >= 3.9."""

from dataclasses import dataclass
from math import comb
from random import Random


# Rows have (exponent of R = 2^T, extra binary exponent, digit multiplier).
LOW = ((0, 0, 1),)
MID = ((0, 0, 3), (0, 2, 3), (1, 4, 1), (2, 0, 1))
HIGH = ((1, 0, 27), (2, 0, 27), (4, 0, 9), (6, 0, 3),
        (7, 2, 3), (21, 0, 1), (24, 0, 1))
ROWS = LOW, MID, HIGH


def exact(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q


def moment(row, r, R, j=0):
    """Coefficient of X^j in the moment M_r(R+X)."""
    return sum((1 << e) * comb(h, j) * R**(h-j) * 3**((r-1)*t) * v**r
               for t, (h, e, v) in enumerate(row) if h >= j)


def turn(x, y, p):
    """Pick a suffix of doublings to take unit x to y modulo 3^p."""
    assert p >= 1 and x % 3 and y % 3
    k = int(x % 3 != y % 3)
    period = 2
    modulus = 3
    for _ in range(1, p):
        modulus *= 3
        k, = [j for j in (k, k+period, k+2*period)
              if (x*pow(2, j, modulus)-y) % modulus == 0]
        period *= 3
    assert 0 <= k < 4*3**(p-1) and (x*pow(2, k, modulus)-y) % modulus == 0
    return k


def residue(L, modulus):
    """Evaluate the exact inverse chain modulo modulus, checking divisibility."""
    D = len(L)-1
    assert L[0] == 0 and all(x < y for x, y in zip(L, L[1:]))
    den = 3**D
    big = den*modulus
    a = 4*pow(2, L[-1], big)
    for i, exponent in enumerate(L[:-1]):
        a -= 3**(D-1-i)*pow(2, exponent, big)
    return exact(a % big, den)


def check_orbit(L, y, modulus):
    """Run the actual shortcut map in exact sparse binary arithmetic.

    N/den is kept as a sum of signed powers of two over a small odd
    denominator. No probabilistic equality checks or truncated values.
    """
    D = len(L)-1
    den = 3**D
    N = {L[i]: -3**(D-1-i) for i in range(D)}
    N[L[D]] = 4
    elapsed = 0
    for i in range(D):
        # Integrality at every node. The odd denominator preserves parity.
        assert sum(c*pow(2, e, den) for e, c in N.items()) % den == 0
        assert N[0] % 2 == 1
        if i == 0:
            rem = sum(c*pow(2, e, den*modulus) for e, c in N.items())
            assert exact(rem, den) % modulus == y % modulus
        # 3x+1 cancels the constant term exactly.
        den = exact(den, 3)
        assert N.pop(0) == -den
        gap = L[i+1]-L[i]
        assert min(N) == gap > 0
        # One odd step and gap-1 even steps. Every term is divisible
        # by 2^gap and the denominator is odd, so each halving is valid.
        N = {e-gap: c for e, c in N.items()}
        elapsed += gap
    assert den == 1 and N == {0: 4} and elapsed == L[-1]
    # Positivity of every integer follows backwards from the last 4.


def direct_orbit(L, y, modulus, single_steps):
    """Independent ordinary Python integers for the smaller witnesses."""
    x = 4
    gaps = [b-a for a, b in zip(L, L[1:])]
    for g in reversed(gaps):
        x = exact((x << g)-1, 3)
        assert x > 0 and x % 2
    assert x % modulus == y % modulus
    if single_steps:
        for _ in range(L[-1]):
            x = (3*x+1 if x & 1 else x) >> 1
    else:
        for g in gaps:
            assert x % 2
            before = x = (3*x+1)//2
            x >>= g-1
            assert x << (g-1) == before
    assert x == 4


@dataclass(frozen=True)
class Block:
    layer: int
    place: int
    first: int
    shifts: tuple
    cap: int

    def apply(self, exponents, m):
        assert 0 <= m <= self.cap
        for t, c in enumerate(self.shifts):
            exponents[self.first+t] += c*m


class Plan:
    def __init__(self, s, b, d, caps=None, high_scale=1):
        assert s >= 2 and b >= 1 and b*d >= s+2
        self.s, self.b, self.d = s, b, d
        self.T = T = 3**s
        self.q = q = 3**b+1
        self.D = D = 12*d+1
        self.prec = (T, 3*T**2, 27*T**3, 27*T**4)
        self.ratios = (3*T, 9*T, T)
        assert q**d >= 9*T and self.prec[-1] == 3**(4*s+3)
        self.bound = 2*3**(s+b+12*d+1)
        self.u = u = exact(4**T-1, 3)
        R = 2**T
        assert exact(R+1, 3*T) % 3 and exact(u, T) % 3
        self.lin = lin = 2*u-3*u*u+6*u**3
        self.units = []
        self.L = [0]
        self.blocks = [[], [], []]
        end = 0
        for layer, row in enumerate(ROWS):
            step = self.prec[layer]
            ratio = self.ratios[layer]
            assert step*ratio == self.prec[layer+1]
            scale = high_scale if layer == 2 else 1
            c = exact(lin*moment(row, 1, R), step)*scale*pow(2, -1, ratio) % ratio
            assert c % 3
            self.units.append(c)
            for place in range(d):
                start = end+1
                head = start+turn(pow(2, start, 9*T), scale*q**place, s+2)
                assert pow(2, head, 9*T) == scale*q**place % (9*T)
                assert 1 <= head-end <= 12*T
                i = len(self.L)
                shifts = tuple(2*T*3**(i+t)*v for t, (_, _, v) in enumerate(row))
                cap = q-1 if caps is None else caps[layer]
                assert 0 <= cap < q
                self.blocks[layer].append(Block(layer, place, i, shifts, cap))
                self.L.extend(head+h*T+e for h, e, _ in row)
                assert self.L[i] > end and self.L[-1] <= head+24*T
                assert all(a <= b0 for a, b0 in zip(shifts, shifts[1:]))
                assert shifts[-1] == 2*T*3**(len(self.L)-1)
                end = self.L[-1]+shifts[-1]*cap
        assert len(self.L) == D
        self.terminal_min = end+1
        self.base_mod = T*3**D
        self.S = sum(3**(D-1-i)*pow(2, a, self.base_mod)
                     for i, a in enumerate(self.L)) % self.base_mod
        assert self.S % 3
        assert 108*d <= 3**(D-1)
        assert end <= 108*d*T+T*(q-1)*(3**D-3)
        assert self.terminal_min-1+4*T*3**(D-1) < self.bound

    def seed(self, y):
        """Only y modulo T is used. The padding was fixed before choosing y."""
        goal = self.S+3**self.D*(y % self.T)
        x = 4*pow(2, self.terminal_min, self.base_mod)
        final = self.terminal_min+turn(x, goal, self.s+self.D)
        assert final < self.bound
        L = self.L+[final]
        assert residue(L, self.T) == y % self.T
        return L

    def digits(self, z):
        assert 0 <= z < self.q**self.d
        parts = []
        for _ in range(self.d):
            z, m = divmod(z, self.q)
            parts.append(m)
        assert z == 0
        return parts

    def add(self, L, layer, z):
        for block, m in zip(self.blocks[layer], self.digits(z)):
            block.apply(L, m)

    def lift(self, y):
        assert y % 3
        L = self.seed(y)
        digits = []
        for layer, ratio in enumerate(self.ratios):
            old, new = self.prec[layer:layer+2]
            residual = exact(residue(L, new)-y, old)
            z = residual*pow(self.units[layer], -1, ratio) % ratio
            self.add(L, layer, z)
            digits.append(z)
            assert residue(L, new) == y % new
        check_orbit(L, y, self.prec[-1])
        return L, digits

    def check_digits(self):
        """Check each single digit for each head and all canonical layer values."""
        T, u = self.T, self.u
        modulus = self.prec[-1]
        for layer, ratio in enumerate(self.ratios):
            old, new = self.prec[layer:layer+2]
            c = self.units[layer]
            tables = []
            for block in self.blocks[layer]:
                table = []
                for m in range(self.q):
                    delta = 0
                    for t, (_, _, v) in enumerate(ROWS[layer]):
                        i = block.first+t
                        a = v*m
                        den = 3**(i+1)
                        # Calculate the true quotient modulo the final precision.
                        F = exact(pow(4, T*3**i*a, den*modulus)-1, den)
                        cubic = (self.lin*a+den*(u*u-3*u**3)*a*a
                                 + 3**(2*i+1)*u**3*a**3)
                        assert (2*F-cubic) % modulus == 0
                        delta += F*pow(2, self.L[i], modulus)
                    assert (delta-old*c*self.q**block.place*m) % new == 0
                    table.append(delta % new)
                tables.append(table)
            seen = set()
            for z in range(ratio):
                total = sum(table[m] for table, m in zip(tables, self.digits(z)))
                seen.add(exact(total, old) % ratio)
            assert seen == set(range(ratio))


def sample(plan, rng):
    n = plan.prec[-1]
    targets = {1, 2, n-1, n-2, n+1, 2*n-1}
    for j in range(1, 4*plan.s+4):
        for a in (-2, -1, 1, 2):
            targets.add(3**j+a)
    for _ in range(64):
        targets.add(3*rng.randrange(n//3)+rng.choice((1, 2)))
    for y in sorted(targets):
        plan.lift(y)
    # Force digit strings near carries, including all-zero and maximal
    # canonical residues in all three layers. Recover them through lift().
    stress = {(0, 0, 0), tuple(r-1 for r in plan.ratios)}
    for j in range(plan.d):
        for e in (-1, 0, 1):
            stress.add(tuple((plan.q**j+e) % r for r in plan.ratios))
    for parts in sorted(stress):
        L = plan.seed(1)
        for layer, z in enumerate(parts):
            plan.add(L, layer, z)
        y = residue(L, n)
        actual, recovered = plan.lift(y)
        assert recovered == list(parts) and actual == L
    return len(targets)+len(stress)


def compact(s, digits):
    """Smaller padding for a known digit box, to test ordinary big integers.

    First enforce integrality modulo 3^D, then read off the low target.
    Calling lift(y) must recover both the terminal exponent and the digits.
    """
    T = 3**s
    best = None
    for j in range(6*T):
        p = Plan(s, s+2, 1, caps=digits, high_scale=pow(2, j, 9*T))
        D = p.D
        start = p.terminal_min
        end = start+turn(4*pow(2, start, 3**D), p.S, D)
        L = p.L+[end]
        if residue(L, 3) == 0:
            L[-1] += 2*3**(D-1)
        assert residue(L, 3)
        for layer, z in enumerate(digits):
            p.add(L, layer, z)
        y = residue(L, p.prec[-1])
        if best is None or L[-1] < best[0][-1]:
            best = L, y, p
    L, y, plan = best
    assert plan.lift(y) == (L, list(digits))
    direct_orbit(L, y, plan.prec[-1], single_steps=(digits[-1] == 0))
    return L[-1]


def main():
    if not __debug__:
        raise SystemExit("Assertions required. Run Python without -O.")
    assert moment(MID, 1, -1) == moment(MID, 2, -1) == 0
    assert moment(MID, 1, -1, 1) == 14
    assert [moment(HIGH, 1, -1, j) for j in range(3)] == [0, 0, -60]
    assert [moment(HIGH, 2, -1, j) for j in range(2)] == [0, 0]
    assert moment(HIGH, 3, -1) == 0
    rng = Random(20270101)
    for s in (2, 3, 4):
        checked = 0
        for d in (1, 2, 3):
            b = (s+2+d-1)//d
            p = Plan(s, b, d)
            p.check_digits()
            checked += sample(p, rng)
        ordinary = compact(s, (1, 1, 0))
        shifted = compact(s, (1, 1, 1))
        print(f"s={s}, modulus=3^{4*s+3}, d=1,2,3: {checked} sparse orbits, "
              f"{ordinary} individual steps, {shifted} steps with even runs batched")
    print("All integer checks passed. These finite checks are not a Lean proof.")


if __name__ == "__main__":
    main()
