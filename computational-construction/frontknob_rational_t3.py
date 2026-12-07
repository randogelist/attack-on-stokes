#!/usr/bin/env python3
"""RATIONAL_PATH_V1: exact rational T^3 NSE certificate checker.

B-Tier reference source, not executed or formally verified.
The mathematical model has unbounded finite memory/integer arithmetic.
The exhaustive inner net and code search are deliberately impractical.
Resource or implementation errors are UNKNOWN, never negative NSE evidence.

Angular torus (R/2pi Z)^3, normalized Haar measure, viscosity 1.
H^s squared norm is sum_k (1+|k|^2)^s |v_k|^2.
See ../docs/FRONTKNOB_RATIONAL_CERTIFICATE_MACHINE.txt.
"""
from fractions import Fraction as F
from itertools import product, count
import argparse
import json
import sys
from pathlib import Path

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

C = 256
Z = (F(0), F(0))
ZV = (Z, Z, Z)


class Invalid(ValueError):
    """Malformed or mathematically rejected finite certificate."""


def need(test):
    if not test:
        raise Invalid("certificate constraint failed")


def rational(x):
    need(type(x) is int or type(x) is str)
    return F(x)


def ca(a, b):
    return (a[0] + b[0], a[1] + b[1])


def cs(c, a):
    return (c * a[0], c * a[1])


def cm(a, b):
    return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])


def cj(a):
    return (a[0], -a[1])


def ci(a):
    return (-a[1], a[0])


def va(a, b):
    return tuple(ca(x, y) for x, y in zip(a, b))


def vs(c, a):
    return tuple(cs(c, x) for x in a)


def k2(k):
    return sum(x*x for x in k)


def dot(k, v):
    out = Z
    for j in range(3):
        out = ca(out, cs(k[j], v[j]))
    return out


def project(k, v):
    # Orthogonal real rational Leray matrix at nonzero integer frequency.
    if not k2(k):
        return ZV
    z = dot(k, v)
    return tuple(ca(v[j], cs(-F(k[j], k2(k)), z)) for j in range(3))


def half(k):
    return next((x for x in k if x != 0), 0) > 0


def neg(k):
    return tuple(-x for x in k)


def put_pair(out, k, v):
    # k in the fixed half-lattice; add both modes for real symmetry.
    if v != ZV:
        out[k] = v
        out[neg(k)] = tuple(cj(x) for x in v)


def state(raw):
    # Each row: [kx,ky,kz,re0,im0,re1,im1,re2,im2].
    # Real rational components are ints or Fraction-compatible strings.
    need(type(raw) is list)
    out, seen = {}, set()
    for row in raw:
        need(type(row) is list and len(row) == 9)
        k = tuple(row[:3])
        need(all(type(x) is int for x in k) and half(k) and k not in seen)
        seen.add(k)
        v = tuple((rational(row[3+2*j]), rational(row[4+2*j])) for j in range(3))
        need(dot(k, v) == Z)
        put_pair(out, k, v)
    return out


def lin(*terms):
    # terms are (real rational coefficient, sparse full-lattice state).
    out = {}
    for c, a in terms:
        for k, v in a.items():
            out[k] = va(out.get(k, ZV), vs(c, v))
    return {k: v for k, v in out.items() if v != ZV}


def norm2(a, s):
    return sum((1+k2(k))**s * sum(x*x+y*y for x, y in v)
               for k, v in a.items())


def nonlinear(v):
    # Full convolution: include EVERY generated frequency, not just
    # the path support. P div(v tensor v) coefficient is
    # i P_k sum_{p+q=k} v_p (k dot v_q).
    raw = {}
    for p, vp in v.items():
        for q, vq in v.items():
            k = tuple(p[j]+q[j] for j in range(3))
            if not k2(k):
                continue
            z = dot(k, vq)
            term = tuple(cm(x, z) for x in vp)
            raw[k] = va(raw.get(k, ZV), term)
    out = {k: tuple(ci(x) for x in project(k, w)) for k, w in raw.items()}
    return {k: w for k, w in out.items() if w != ZV}


def residual(v, derivative):
    # r = v_t - Delta v + P div(v tensor v).
    minus_laplace = {k: vs(k2(k), w) for k, w in v.items()}
    return lin((1, derivative), (1, minus_laplace), (1, nonlinear(v)))


def segment_residual_bound(a, b, dt, rho):
    # v(theta)=(1-theta)*a+theta*b. Its residual is quadratic.
    # Bernstein coefficients: r(0), 2r(1/2)-(r(0)+r(1))/2, r(1).
    derivative = lin((-1/dt, a), (1/dt, b))
    middle = lin((F(1, 2), a), (F(1, 2), b))
    r0 = residual(a, derivative)
    r2 = residual(b, derivative)
    rm = residual(middle, derivative)
    r1 = lin((2, rm), (F(-1, 2), r0), (F(-1, 2), r2))
    return all(norm2(r, 3) <= rho*rho for r in (r0, r1, r2))


def parameters(h, R):
    need(type(h) is int and h >= 1)
    need(type(R) is int and R >= 2)
    denominator = 64*C*C*R*R
    k = (denominator - 1).bit_length()
    step_denominator = 1 << k
    L = h*step_denominator + 1
    T = F(L, step_denominator)
    rho = F(1, 1 << (L+4))
    return k, L, T, rho


def check_path(raw, center, R, T, rho):
    # List of [rational time, state] knots, affine between them.
    need(type(raw) is list and len(raw) >= 2)
    prev_t, prev = None, None
    for i, knot in enumerate(raw):
        need(type(knot) is list and len(knot) == 2)
        t, v = rational(knot[0]), state(knot[1])
        need(norm2(v, 3) <= (R-1)**2)
        if i == 0:
            need(t == 0 and v == center)
        else:
            need(prev_t < t <= T)
            need(segment_residual_bound(prev, v, t-prev_t, rho))
        prev_t, prev = t, v
    need(prev_t == T)


def ceil(x):
    return -(-x.numerator // x.denominator)


def inner_net(m, eps):
    """A fixed ordered rational H^3 eps-net INSIDE the H^4 m-ball.

    Mathematical exhaustive enumeration only; duplicates retain their
    distinct list indices. No numerical norm or equality tests.
    """
    need(type(m) is int and m >= 1 and 0 < eps <= 1)
    N = ceil(8*m/eps) + 1
    keys = [k for k in product(range(-N, N+1), repeat=3) if half(k)]
    D = 6*len(keys)
    B = (1+3*N*N)**2
    q = eps/(64*B*D)
    limit = ceil(m/q)
    # Stream all coefficient tuples in lexicographic grid order.
    # The physical implementation can exhaust memory/time even here.
    for digits in product(range(-limit, limit+1), repeat=D):
        a = {}
        for j, k in enumerate(keys):
            v = tuple((q*digits[6*j+2*i], q*digits[6*j+2*i+1]) for i in range(3))
            put_pair(a, k, project(k, v))
        if norm2(a, 4) <= m*m:
            yield a


def verify(h, m, certificate):
    """Exact finite acceptance predicate for a decoded certificate.

    Resource exceptions intentionally propagate. They are not False.
    """
    try:
        need(type(h) is int and h >= 1 and type(m) is int and m >= 1)
        need(type(certificate) is dict and set(certificate) == {"R", "paths"})
        R, paths = certificate["R"], certificate["paths"]
        need(type(R) is int and R >= 2)
        need(type(paths) is list and len(paths) >= 1)
        _, _, T, rho = parameters(h, R)
        n = 0
        for center in inner_net(m, rho):
            need(n < len(paths))
            check_path(paths[n], center, R, T, rho)
            n += 1
        need(n == len(paths))
        return True
    except (Invalid, ValueError, ZeroDivisionError, TypeError):
        return False


def no_float(_):
    raise Invalid("use rational strings or integers, not JSON floating values")


def decode_json(raw):
    # Deterministic standard JSON parsing; floating values are forbidden.
    # Duplicate object keys are rejected.
    def unique(pairs):
        obj = {}
        for k, v in pairs:
            need(k not in obj)
            obj[k] = v
        return obj
    return json.loads(raw.decode("utf-8"), parse_float=no_float,
                      parse_constant=no_float, object_pairs_hook=unique)


def encode_bytes(raw):
    return (1 << (8*len(raw))) + int.from_bytes(raw, "big")


def decode_code(B):
    need(type(B) is int and B >= 1)
    bits = B.bit_length()-1
    need(bits % 8 == 0)
    return (B-(1 << bits)).to_bytes(bits//8, "big")


def predicate(h, m, B):
    """C(h,m,B): B is a natural-number code of a certificate."""
    try:
        return verify(h, m, decode_json(decode_code(B)))
    except (Invalid, ValueError, UnicodeError, RecursionError):
        # The accepted schema has fixed bounded nesting. Deep malformed
        # JSON does not require extending the host parser stack.
        return False


def search(h, m):
    """Partial recursive reference search (ideal unbounded resources).

    Enumerates ALL codes, no heuristic cutoff. A real timeout/OOM is
    UNKNOWN; this function is not a practical NSE solver.
    """
    need(type(h) is int and h >= 1 and type(m) is int and m >= 1)
    for B in count(1):
        if predicate(h, m, B):
            cert = decode_json(decode_code(B))
            return B, cert["R"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    ck = sub.add_parser("check", help="check an existing JSON certificate")
    ck.add_argument("h", type=int)
    ck.add_argument("m", type=int)
    ck.add_argument("file", type=Path)
    sr = sub.add_parser("search", help="impractical exhaustive reference search")
    sr.add_argument("h", type=int)
    sr.add_argument("m", type=int)
    args = parser.parse_args()
    try:
        if args.mode == "check":
            raw = args.file.read_bytes()
            try:
                accepted = verify(args.h, args.m, decode_json(raw))
            except (Invalid, ValueError, UnicodeError, RecursionError):
                accepted = False
            print("ACCEPTED_CERTIFICATE" if accepted else "REJECTED_CERTIFICATE")
            return 0 if accepted else 1
        B, R = search(args.h, args.m)
        print(json.dumps({"status": "ACCEPTED_CERTIFICATE", "B": str(B), "R": R}))
        return 0
    except Exception as exc:
        # Distinguish machine/host failure from rejection of a certificate.
        print("UNKNOWN:", type(exc).__name__, str(exc), file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print("UNKNOWN: interrupted", file=sys.stderr)
        return 130


if __name__ == "__main__":
    raise SystemExit(main())
