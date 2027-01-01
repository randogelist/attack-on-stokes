"""Reproduce the 139 cubic witnesses using only their proposed lengths.

The mesh is a search choice. All fitting after the lengths are fixed is
integer arithmetic. Validity is checked separately in Certificate.lean.
"""
from math import comb, isqrt
import re
import check
import replay

M = 262145


def evaluate(p, t):
    a, b, c, d = p
    return a + t*(b + t*(c + t*d))


def lower(p, h):
    """Lower bound by the minimum normalized Bernstein coefficient."""
    m = len(p) - 1
    return min(sum(p[j]*h**j*comb(m-j, s-j) for j in range(s+1)) // comb(m, s)
               for s in range(m+1))


def invert(y):
    """Solve v + M times the forward difference of v = y."""
    a, b, c, d = y
    c -= 3*M*d
    b -= M*(2*c + 3*d)
    a -= M*(b + c + d)
    return [a, b, c, d]


def fit(start, y, h, num, den):
    def bid(v):
        return isqrt(num*v//den) - 1

    if h == 1:
        return [start, (y[0]-start)//M, 0, 0], [max(0, bid(start)), 0, 0, 0]

    # Subtract a multiple of t²(h-t) or t(h-t)² on the input side.
    # This fits the known initial value with a nonnegative residual.
    e = invert(y)
    g = invert([0, 0, h, -1] if e[0] >= start else [0, h*h, -2*h, 1])
    v = [start] + [(e[j]*g[0] - (e[0]-start)*g[j])//g[0] for j in range(1, 4)]
    n = h//3
    assert n > 0 and h == 3*n
    a, b, c, d = [bid(evaluate(v, j*n)) for j in range(4)]
    # Interpolate the four square roots and round the coefficients down.
    w = (d-3*c+3*b-a)//(6*n**3)
    z = (c-2*b+a)//(2*n*n) - 3*n*w
    f = [a, (b-a)//n - n*z - n*n*w, z, w]
    # Reduce the constant term enough to cover the worst square residual.
    sq = replay.square([a+1, *f[1:]])
    slack = lower([num*u-den*s for u, s in zip(v+[0]*3, sq)], h)
    if slack < 0:
        minimum = lower(f, h)
        drop = -(slack//(den*minimum))
        assert 0 < drop <= minimum
        f[0] += slack//(den*(2*minimum-drop))
    return v, f


def regenerate():
    coefficients = [
        check.S*g*(1-check.Q(j, 49999999))*2**(2*e-d)/check.Q(".525333")
        for g, j, e, d in zip(check.G, check.J, check.exponents, check.exponents[1:])
    ]
    text = replay.read("Certificate")
    chunks = re.findall(r"def chunk\d+ : List Block := \[([^\]]+)\]", text)
    start, k, count = [0]*5, 1, 0
    for chunk in chunks:
        values = list(map(int, re.findall(r"-?\d+", chunk)))
        assert len(values) % 41 == 0
        for offset in range(0, len(values), 41):
            h = values[offset]
            y = [int(check.S*check.bounds[-1][1]), 0, 0, 0]
            for i in reversed(range(5)):
                q = coefficients[i]
                v, f = fit(start[i], y, h, q.numerator, q.denominator)
                j = offset + 1 + 8*i
                assert v+f == values[j:j+8], (k, i)
                start[i], y = evaluate(v, h), f
            k += h
            count += 1
    assert k == 1073925 and count == 139
    print("Reproduced all", 40*count, "integer coefficients.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    regenerate()
