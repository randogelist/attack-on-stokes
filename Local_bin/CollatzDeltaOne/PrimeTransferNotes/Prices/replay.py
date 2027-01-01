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


def chain_paths():
    # Build exactly the representatives of Shortcut.chain. The first
    # matching power suffices for the small examples.
    def turn(x, y, T):
        a = x % (3*T)
        for k in range(4*T):
            if a == y % (3*T):
                return k
            a = (2*a) % (3*T)
        raise AssertionError("uncovered unit")

    def build(T, q, d):
        ramp = q is None
        width = (d+1)*(d+4)//2
        if not d:
            def zero(j):
                assert 0 <= j < 2*T*(9 if ramp else q)
                return 4 << j, j
            return 4, zero
        p, prev = build(3*T, q, d-1)
        if ramp:
            q = 3**(d+2)+4
        w = 1 << turn(q-3, 1, T)
        k = turn(2*p, 3*w+1, T)
        x = ((2*p << k)-1)//3
        assert x % 3 and (x*q-3*x-1) % T == 0

        def lift(j):
            assert 0 <= j < 2*T*(3**width if ramp else q**(d+1))
            m, r = divmod(j, 2*T*q)
            v, n = prev(6*T*m)
            z, rem = divmod((2*v << k)-1, 3)
            assert rem == 0 and z % 2 == 1
            assert ((3*z+1) >> (k+1)) == v
            n += k+1+r
            if ramp:
                assert n < 4*(d+1)*T*3**(d+2)
            else:
                assert n+4*T*q < 6*3**d*T*q
            assert ((z << r)-(x << j)) % (3*T*T) == 0
            return z << r, n

        return x, lift

    for s, b, d in [(1, 1, 1), (2, 1, 2), (3, 1, 3), (4, 2, 2)]:
        T = 3**s
        modulus = 3*T*T
        x, lift = build(T, 3**b+4, d)
        seen = set()
        for j in range(2*T*T):
            z, n = lift(j)
            assert n < 2*3**(s+d+b+2)
            seen.add(z % modulus)
        assert seen == {y for y in range(modulus) if y % 3}
        print("Chain depth, modulus, units reached =", d, modulus, len(seen))


    # Variable radices as in Shortcut.Ramp.reach. The last case samples
    # both sides of every radix change without scanning every unit.
    for s, d in [(1, 0), (4, 1), (5, 2)]:
        T = 3**s
        modulus = 3*T*T
        assert s+1 <= (d+1)*(d+4)//2
        x, lift = build(T, None, d)
        indices = range(2*T*T)
        if s == 5:
            step = 2*T*(3**(d+2)+4)
            indices = [j for j in indices if j % step in (0, 1, step-1) or j == 2*T*T-1]
        seen = set()
        for j in indices:
            z, n = lift(j)
            assert n < 4*(d+1)*T*3**(d+2)
            assert z % modulus == x*pow(2, j, modulus) % modulus and z % 3
            seen.add(z % modulus)
        assert len(seen) == len(indices)
        print("Variable-radix depth, modulus, units checked =", d, modulus, len(seen))


def paired_stages():
    base, pairs = read("Warmup"), read("PairedMoments")
    spans = {}
    for idx, g, n in re.findall(
            r"theorem width(\d+) : binSpan \(2\*(\d+)\) = (\d+)", base + pairs):
        g = int(g)
        assert g == int(idx)
        spans[g] = sum(isqrt(comb(2*g, j)) + 1 for j in range(2*g+1))
        assert spans[g] == int(n)
    rows = re.findall(
        r"theorem row(\d+) : Eighth.Stage (\d+) (\d+) :=\s+"
        r"advance row(\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)\s+"
        r"\((\d+) / 1000000\) \((\d+) / 1000000\) \((\d+) / 1000000\)", base)
    assert len(rows) == 12 and "row8 : Eighth.Stage 8 84" in base
    first = re.search(
        r"refine build (20 4 5 5 7 30 44)\s+"
        r"\((\d+) / 1000000\) \((\d+) / 1000000\) \((\d+) / 1000000\)", base)
    assert first
    rows.insert(0, (8, 8, 84, 7, *first.group(1).split(), *first.groups()[1:]))
    exponents = {}
    for i, row in enumerate(rows, 8):
        idx, k, p, last, m, a, b, g, u, v, w, A, B, M = map(int, row)
        assert idx == k == i == last+1 and m >= 20
        assert p == (84 if i == 8 else exponents[last]+m)
        exponents[i] = p
        assert (2*u)**2+2 <= 4*(2**m//412+1)
        assert (2*v)**2+2 <= 2*2**m+4 and (2*w)**2+2 <= 3*2**m+4
        ratios = Q(205,100), Q(419,100), Q(510,100)
        for depth, r, R, N in zip((a, b, g), (u, v, w), ratios, (A, B, M)):
            assert 2 <= depth <= 35 and 0 < 2*r <= 2**(2*depth-3)
            cap = Q(N, 10**6)
            assert 0 < cap <= 5**8 and R**k <= cap**8
            assert 3*cap**2*spans[depth]**2 <= 16*r*Q(989,1000)**2*2**(2*depth)
    steps = re.findall(
        r"theorem row(\d+) : Eighth.Stage (\d+) (\d+) :=\s+"
        r"Paired.pair (?:Warmup\.)?row(\d+) (\d+) (\d+) (\d+) (\d+)", pairs)
    assert len(steps) == 22
    params = [(Q(101,50), 2100), (Q(9,2), Q(202,100)), (Q(49,10), Q(1291,1000))]
    for i, row in enumerate(steps, 11):
        idx, j, p, k, e, a, b, g = map(int, row)
        assert idx == j == k+2 == 2*i and e >= 54 and exponents[k]+e == p
        exponents[j] = p
        for depth, (R, U) in zip((a, b, g), params):
            assert 2 <= depth <= 35 and R**j <= 5**64
            price = (3*spans[depth]**2)**4
            scale = (16*Q(989,1000)**2*2**(2*depth))**4
            assert price*R**j <= scale*2**(4*(2*depth-4))
            assert price*R**k*U**2 <= scale*2**e
    for order in (7, 8):
        power = int(match(rf"paired{order} : Staged.Bound {order} (\d+)", pairs))
        assert (exponents[8*order]+7)//8 == power
        print("Moment order, accumulated eighths, power =", order, exponents[8*order], power)
    print(len(spans), "binomial spans,", len(rows), "initial and", len(steps), "paired rows.")
    return (exponents[56]+7)//8


def clipping():
    k = 24000
    assert 2**34*k**2 < 10**19 and 5*(2*72000**2+1) <= 4*2**34
    assert Q(3,2)**3 * Q(491,625)**5 >= 1
    assert (1+Q(3,2))*Q(491,625) == 2*Q(491,500)
    # Bound 8 log n + k log(.982) + 24 log 2 by a decreasing affine function.
    assert Q(16, 2**16) < Q(9,500)
    assert ((8*34+16*16+24)*Q(693147181,10**9)
            + 16*(Q(k+1, 2**16)-1) - Q(9,500)*k) <= 0
    assert Q(1,72000*4) + Q(2,2**24) <= Q(1,2**18)
    assert Q(1,2**20)+Q(2,2**18) <= Q(1,340)**2
    print("Clipping, exponential tail, and second moment factors checked.")


def refined():
    clipping()
    power = paired_stages()
    step, energy = read("NarrowStep"), read("RefinedEnergy")
    D = int(match(r"def D : ℕ := (\d+)", step))
    boost = int(match(r"def boost : ℝ := (\d+)", energy.split("namespace Small")[1]))
    L = int(match(r"aggregate \(L := (\d+)\)", energy.split("namespace Small")[1]))
    assert f"def C : ℝ := (1001/100)^7 * 2^{power}" in energy
    # For p >= 40000, 5*i <= 3*p+15 and 65*b <= 2*p imply 149*(i+b) <= 94*p.
    margin = 94 - 149*(Q(3,5) + Q(2,65))
    assert 40000*margin >= 3*149 and 3**94 <= 2**149
    # t >= 34*d gives m >= 33*d. Keep q=floor(d/100) for the barrier.
    assert "def chainStart : ℕ := 34 * D" in step
    assert (2*(33-Q(1,100))-65*(1+Q(1,100))) * D >= 65
    assert D >= 10**19 and 34*(D+1) <= Q(3401,100)*D
    assert boost**2 <= 1400*34*D and L**2 <= D and L >= 100000
    # Tangent for log n at 2^64, checked at D and in the linear coefficient.
    tilt = Q(49,100)*Q(2,L)**2
    assert tilt >= Q(8,2**64)
    assert (8*64-216)*Q(693147181,10**9) + 8*(Q(D,2**64)-1) <= tilt*D
    budget = (8*2**216 + Q(41,13600)*Q(1001,100)**7*2**power/boost)/L**2
    geom = 2**5*120*Q(100,99)*100**5
    reserve = 1400*Q(3401,100)**5*(budget+100**5*geom)/(3*(34*D)**3)
    assert 0 <= reserve <= Q(91,1000)
    final = read("NarrowDensity")
    s = 3*34*D//10+1
    assert 5*(2*s+1) == 3*34*D+15
    d = int(match(r"def d : ℕ := (\d+)", final))
    b = int(match(r"def b : ℕ := (\d+)", final))
    assert (d+1)*(d+4)//2 >= s+1 and 2*(d+1) <= 3**b
    rank = s+d+b+3
    k = int(match(r"RampBound.decimal \(k := (\d+)", final))
    N = int(match(r"theorem natural_density[\s\S]*?\(10:ℕ\)\^(\d+)", final))
    assert 3**91526 <= 10**43669 and rank-1 < 91526*k and 43669*k <= N < 10**20
    print("Reserve =", float(reserve), "rank =", rank, "decimal exponent =", N)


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
    chain_paths()
    refined()
    trial_sources()
    quotes()
    ledger()
    crossing()
