"""Interval proof for Peng's problem. Run python verify.py [certificate.json].
Requires python-flint 0.9.0. No search routine is imported.
Based on the window strategy in Cameron-Lyons' notes 2981638 and 2981640.
"""
import json
import sys
import hashlib
from pathlib import Path
from fractions import Fraction as Rat
from bisect import bisect_right
from flint import arb, arb_series, fmpq, ctx

ctx.prec = 128
ctx.cap = 2


def require(condition, explanation):
    if not condition:
        raise ArithmeticError(explanation)


def ball(n):
    x = Rat(n)
    return arb(fmpq(x.numerator, x.denominator))


def mesh():
    out = []
    for a, b, steps in [(1, 2, 1200), (2, 4, 400), (4, 9, 200),
                        (9, 27, 100), (27, 55, 50), (55, 108, 25),
                        (108, 180, 5), (180, 640, 1)]:
        out.extend(Rat(i, steps) for i in range(a * steps, b * steps))
    return out + [Rat(640)]


grid = mesh()
T = grid[-1]
ell = arb(2).log()
gauss = arb.pi().sqrt() / (2 * ell)
overlap = (2 * arb.pi() / 3).sqrt() / ell
young = ball('0.324761')


def prepare(line):
    # lambda_j is proportional to (a-j^2)^2 for j^2 < a.
    p, R, a, s, z, u, v = map(Rat, line)
    require(min(p, R, s, z) > 0 and a > 1, 'nonpositive parameter')
    j = 1
    norm = moment = cube = Rat(0)
    while j * j < a:
        d = a - j * j
        norm += d**2
        moment += j*j*d**2
        cube += d**3
        j += 1
    M = ball(moment / norm)
    B = (young * ball(cube**2 / norm**3)).root(3)
    p, R, s, z, u, v = map(ball, (p, R, s, z, u, v))
    require(ball(T) > R * arb(2).sqrt(), 'tail, forward window')
    require((R * ball(T)).log() - ell/2 > s*s/2, 'tail, reciprocal window')
    require(ball(T).log() > 4*s*s*abs(v)/3, 'tail, Gaussian term')
    return (p * M, 2*p*(M-1), 2*p*B*z*z/3, 4*p*B*s*overlap/(3*z),
            R.log(), s, u, v)


def window(t, s):
    return s * gauss * (((t + ell/2)/s).erf() - ((t - ell/2)/s).erf())


def verify(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    target = Rat(data['bound'])
    require(2 < target < Rat('2.00355'), 'target must improve the benchmark')
    L = ball(target / 2)
    W = [prepare(row) for row in data['rows']]
    require(len(W) > 0, 'missing windows')
    nums = data['H']
    require(len(nums) == len(grid) and all(type(t) is int and t > 0 for t in nums),
            'invalid integer ordinates')
    h = [ball(Rat(t, 10**12)) for t in nums]

    def interpolant(x, midpoint):
        if midpoint >= T:
            return h[-1]
        i = bisect_right(grid, midpoint) - 1
        slope = (h[i+1] - h[i]) / ball(grid[i+1] - grid[i])
        return h[i] + slope * (x - ball(grid[i]))

    def budget(x, side):
        w = x.log()
        value = 2
        for pm, cost, short, broad, c, s, u, v in W:
            value -= cost * window(w-c, s) / x
            if side:
                value -= short * (1-side*w/ell) * (u*w).exp()
            value -= broad * (v*w - 3*w*w/(8*s*s)).exp()
        return value

    def demand(r):
        q = 1/r
        return (1 + q + q*q) / (L * (1+q).sqrt())

    def margins(x, mid):
        side = 1 if mid < 2 else 0
        f = (x*(x+1)).sqrt()
        logf = f.log()
        delta = (1 + 1/x).log()
        discount = sum(pm*window(logf-c, s)*(-(delta/(2*s))**2).exp()
                       for pm, _, _, _, c, s, _, _ in W) / f
        h0 = interpolant(x, mid)
        b0 = budget(x, side) - h0
        b1 = budget(x+1, 0) - interpolant(x+1, mid+1)
        a = budget(1/x, -side)
        b2 = budget(1+1/x, 1) - interpolant(1+1/x, 1+1/mid)
        cover = (h0*b1).sqrt() + (a*b2).sqrt()/(x*x.sqrt())
        return (b0, b1, a, b2, cover + discount - demand(x))

    require(budget(ball(T), 0) > 2*h[-1], 'forward tail budget')
    require(budget(1/ball(T), 0) > 0, 'reciprocal tail budget')
    require(h[-1] > demand(ball(T)), 'tail demand')
    cuts = set(grid)
    cuts.update(t-1 for t in grid if t >= 2)
    cuts.update(1/(t-1) for t in grid if 1 < t <= 2 and 1/(t-1) <= T)
    cuts = sorted(cuts)
    deepest, leaves = 0, 0
    lower = [arb(10) for _ in range(5)]

    points = [Rat(1)]
    def prove(left, right, level):
        nonlocal deepest, leaves
        mid = (left+right)/2
        radius = ball((right-left)/2)
        enclosure = ball(left).union(ball(right))
        jet = margins(arb_series([enclosure, arb(1)]), mid)
        point = margins(ball(mid), mid)
        bounds = []
        for polynomial, centre in zip(jet, point):
            direct = polynomial[0]
            mvt = centre - radius * abs(polynomial[1])
            bounds.append(direct if direct > mvt or not mvt.is_finite() else mvt)
        if all(t > 0 for t in bounds):
            deepest = max(level, deepest)
            leaves += 1
            require(points[-1] == left, 'nonadjacent endpoints')
            points.append(right)
            for i, t in enumerate(bounds):
                if t.lower() < lower[i]:
                    lower[i] = t.lower()
            return
        require(level < 20, f'unresolved on [{left}, {right}]: {bounds}')
        prove(left, mid, level+1)
        prove(mid, right, level+1)

    for lo, hi in zip(cuts, cuts[1:]):
        prove(lo, hi, 0)
    require(points[-1]==640 and leaves==51632, 'unexpected partition')
    names=[]
    source=['/-! Rational endpoints from the 128-bit Arb replay. -/', 'namespace Peng.Grid']
    for i in range(0,len(points),64):
        names.append(f'r{i//64}')
        vals=', '.join(f'({a.numerator},{a.denominator})' for a in points[i:i+64])
        source.append('private def '+names[-1]+' : Array (Nat × Nat) := #['+vals+']')
    source.append('private def block : Array (Array (Nat × Nat)) := #['+', '.join(names)+']')
    source.append('def atIndex (i : Nat) : Nat × Nat := ((block[i / 64]?).getD #[])[i % 64]?.getD (0,1)')
    source.append('theorem first : atIndex 0 = (1,1) := by decide +kernel')
    source.append('theorem last : atIndex 51632 = (640,1) := by decide +kernel')
    source.append('end Peng.Grid')
    gridfile = Path(__file__).resolve().parent.parent / 'Grid.lean'
    payload='\n'.join(source)+'\n'
    if gridfile.exists():
        require(gridfile.read_text(encoding='utf-8')==payload, 'Grid.lean mismatch')
    else:
        gridfile.write_text(payload,encoding='utf-8',newline='\n')
    print('PASS, exact upper bound =', target)
    print('rows, ordinates, initial intervals, verified leaves, max depth =',
          len(W), len(h), len(cuts)-1, leaves, deepest)
    print('Lower bounds on the five margins on [1,640], right limit at 1:')
    for name, value in zip(['m-h', 'm_next-h_next', 'm_recip', 'm_recip_next-h_recip_next', 'coverage'], lower):
        print(name, value)
    print('SHA256', hashlib.sha256(raw).hexdigest())


if __name__ == '__main__':
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('certificate.json'))
