"""Check the Lean data and the cubic certificate with integer arithmetic.

Run python -B replay.py from a checkout. Add --full to reproduce both
adjacent grid entries by the separate column-wise calculation.
"""
from fractions import Fraction as Q
from math import comb, isqrt
import sys
from pathlib import Path
import re

import check

here = Path(__file__).resolve().parent
src = here.parents[1] / "CollatzDeltaOne" / "PrimeTransfer" / "Prices"
if (here / "Columns.lean").is_file():
    src = here


def read(name):
    return (src / (name + ".lean")).read_text(encoding="utf-8")


def match(pattern, s):
    m = re.search(pattern, s)
    assert m, pattern
    return m.group(1)


def quotes():
    data = read("Quotes")
    raw = re.findall(r"private def rec(\d+) : QuoteData :=\s*⟨([^⟩]+)⟩", data)
    assert len(raw) == len(check.bounds) + 1 == 35
    rows = []
    for i, block in raw:
        assert int(i) == len(rows)
        rows.append([Q(v.strip().replace(" ", "")) for v in block.split(",")])
    for i, (l, r, c, d) in enumerate(check.bounds):
        x, y, z, cap, price, upper = rows[i]
        assert (x, rows[i + 1][0], cap, price) == (l, r, c, d)
        assert cap * y + x * price / 768 == check.T0
        assert price * upper**32 >= 768 * cap
        assert z + (r-l)*upper <= rows[i+1][2]
    print("All 34 price intervals agree with the shell tables.")
    x, _, h, *_ = rows[-1]
    y = x*(x/h)**32
    price = Q("1.166209781")*2**19432
    mass = y*3**531/(price*2**(753 + 17416))
    sharp = 2*check.visit*mass/(3*2**65*Q(".693147181"))
    decimal = match(r"([0-9.]+) / 2\^36840 < δ", read("Paper"))
    assert Q(decimal) < sharp*2**36840 < Q(decimal) + Q(1, 10**17)
    print("Lower bound on the paper inputs:", decimal, "times 2^-36840")


def ledger():
    data = read("Ledger")

    def unpack(name):
        table = int(match(r"def " + name + r"Nat .*? := entry (0x[0-9a-fA-F]+)", data), 16)
        return [(table >> (48*j)) % 2**48 for j in range(247)]

    e, f, y = map(unpack, "efy")
    for j in range(25, 246):
        charge = isqrt(e[j]**2 * y[j-3] // 10**12) + 1
        assert y[j+1] == y[j] - f[j] - charge > 0
    assert (y[144], y[246]) == (54880532082, 54788659334)
    print("All 221 ledger transitions agree with the packed price columns.")


def positive(p, end):
    """Integer Bernstein coefficients on the interval [0, end]."""
    m = len(p) - 1
    assert end >= 0
    for s in range(m + 1):
        assert sum(p[j] * end**j * comb(m-j, s-j) for j in range(s+1)) >= 0


def square(p):
    q = [0] * (2*len(p)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(p):
            q[i+j] += a*b
    return q


def blocks(num, den, x, k, goal):
    """Replay the actual signed cubics in Certificate.lean, with no fitting."""
    data = read("Certificate")
    points = re.findall(r"def point\d+ : Point := ⟨([0-9, ]+)⟩", data)
    chunks = re.findall(r"def chunk\d+ : List Block := \[([^\]]+)\]", data)
    assert len(chunks) == len(points) > 0
    n, count, previous = 1, 0, [0]*5
    for chunk, point in zip(chunks, points):
        raw = list(map(int, re.findall(r"-?\d+", chunk)))
        assert len(raw) % 41 == 0
        for offset in range(0, len(raw), 41):
            h = raw[offset]
            count += 1
            n += h
            y = [x, 0, 0, 0]
            for i in reversed(range(5)):
                j = offset + 1 + 8*i
                v, f = raw[j:j+4], raw[j+4:j+8]
                a, b, c, d = v
                assert a <= previous[i]
                positive(v, h)
                positive(f, h-1)
                # Delta v(t) = v(t+1)-v(t).
                dv = [b+c+d, 2*c+3*d, 3*d, 0]
                positive([z-u-262145*w for z, u, w in zip(y, v, dv)], h-1)
                if any(f):
                    sq = square([f[0]+1, *f[1:]])
                    positive([num[i]*u-den[i]*w for u, w in zip(v+[0]*3, sq)], h-1)
                y = f
                previous[i] = a+h*(b+h*(c+h*d))
        assert list(map(int, point.split(","))) == [n, *previous]
    assert n == k
    certified = isqrt(previous[0]*num[0]//den[0])-1
    assert (goal+1)**2 * den[0] <= previous[0]*num[0]
    assert check.S**65536 < (goal**65536 << 14425)
    print("Cubic blocks, certified F(0,K) lower bound, target =", count, certified, goal)


def crossing():
    grid = read("Grid")
    cols = read("Columns")

    def entries(name, n):
        block = match(r"def " + name + r" : ℕ → ℕ\n((?:  \| [^\n]+\n)+)", grid)
        cases = dict(re.findall(r"\| ([0-9_]+) => (\d+)", block))
        return [int(cases.get(str(i), cases.get("_"))) for i in range(n)]

    h, l = entries("num", 5), entries("den", 5)
    assert entries("digits", 6) == check.ns
    assert entries("scaleBits", 6) == check.exponents
    for i, g in enumerate(check.G):
        t = 2*check.exponents[i] - check.exponents[i+1]
        assert Q(h[i], l[i]) == check.S*g*(1-Q(check.J[i], 49999999))*2**t/Q(".525333")
    k = int(match(r"def openingSteps : ℕ := (\d+)", grid))
    goal = int(match(r"(\d+) ≤ F c 0 openingSteps", cols))
    x = int(match(r"if j = 0 then 0 else (\d+)", cols))
    assert x == int(check.S*check.bounds[-1][1])
    assert k == 1073925
    blocks(h, l, x, k, goal)
    if '--full' not in sys.argv:
        return
    v = [0]*5
    for j in range(k):
        old = [max(0, isqrt(v[i]*h[i]//l[i])-1) for i in range(5)]
        tail = x if j else 0
        v = [(262144*a+b)//262145 for a, b in zip(v, old[1:]+[tail])]
    f = isqrt(v[0]*h[0]//l[0])-1
    assert old[0] == 858501135356640743170098
    assert old[0] < goal <= f == 858501337661419686520291
    assert (old[0]**65536 << 14425) <= check.S**65536 < (f**65536 << 14425)
    print("F(0, K-1), F(0, K), K =", old[0], f, k)



def short_paths():
    # Test the shift on every unit at two small precisions.
    for b in (1, 2):
        B = 3**b
        T = B**2
        modulus = 3*T*T
        w = 1 + (B-1)*B
        i = next(i for i in range(2*T) if (4*pow(2, i, 3*T)-3*w-1) % (3*T) == 0)
        k = i+2*T-1
        x = ((8 << k)-1)//3
        seen = set()
        a = x % modulus
        longest = 0
        for j in range(2*T*T):
            m, r = divmod(j, 2*T*(B+4))
            h = k+6*T*m
            z = ((8 << h)-1)//3
            assert (z << r) % modulus == a
            assert z % 2 == 1 and 3*z+1 == 8 << h
            assert h+r+1 < 54*T*B
            assert (z << r) >> r == z and ((3*z+1) >> (h+1)) == 4
            seen.add(a)
            a = (2*a) % modulus
            longest = max(longest, h+r+1)
        assert seen == {y for y in range(modulus) if y % 3}
        print("Modulus, units reached, longest constructed length =", modulus, len(seen), longest)
    # The actual rank and decimal estimate use no enumeration.
    text = read("Unconditional")
    k = int(match(r"decimal \(k := (\d+)\)", text))
    digits = int(match(r"\(10:ℕ\)\^(\d+)\) < δ", text))
    b = 15*2**78+1
    assert 60*2**78+3 <= 4*b+1
    assert 3*b+4 < 60*2**78+3
    assert 3*b+3 < 2251*k and 3**2251 <= 10**1074 and 1074*k <= digits
    print("Short path rank and decimal exponent =", 3*b+4, digits)


def trial_sources():
    # A finite set with enough weight. Success after the first odd
    # return and the other route requirements are separate questions.
    base = 2**14233+(13*2**746-1)//3
    stride, n, modulus = 6*2**746, 2**13471, 3**8972
    assert base % 6 == 1 and stride % 6 == 0
    assert base % modulus+stride*n < modulus and base+stride*n < 2**14234
    assert 3*base+1 == 2**746*(3*2**13487+13) and 3*stride == 2**746*18
    assert 3*2**13487+13+18*n < 2**14233
    assert 512*modulus <= 2**(749+13481)
    assert all(c >= 1 and d >= Q(1,16) for _, _, c, d in check.bounds)
    print("Explicit source sizes, caps, distinct residues and first odd return checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    short_paths()
    trial_sources()
    quotes()
    ledger()
    crossing()
