#!/usr/bin/env python3
"""DISSIPATIVE_SOLENOIDAL_V1: exact rational signed energy-tube checker.

Prepared B-Tier source; not executed or formally verified.
Angular T^3, unit viscosity, normalized Haar measure, H^3/H^4 sectors.
The previous RATIONAL_PATH_V1 and ADAPTIVE_TUBE_V1 remain unchanged.
The coordinate convention and tube schema are NEW and variant-tagged.
All generated nonlinear Fourier frequencies enter the residual check.
"""
from fractions import Fraction as F
from itertools import product, count
from math import isqrt
from pathlib import Path
import argparse
import json
import sys

from frontknob_rational_t3 import (
    Invalid, need, rational, half, k2, put_pair, state, norm2, ceil,
    segment_residual_bound, decode_json, decode_code,
)
from frontknob_adaptive_t3 import SMALL, norm_plus_error_le

VARIANT = "DISSIPATIVE_SOLENOIDAL_V1"
A = 104


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1],
            a[2]*b[0]-a[0]*b[2],
            a[0]*b[1]-a[1]*b[0])


def plane_basis(k):
    # Choose a coordinate axis not parallel to k. The smallest absolute
    # component ensures this for every nonzero k, including axis modes.
    i = min(range(3), key=lambda j: (abs(k[j]), j))
    axis = tuple(int(j == i) for j in range(3))
    p = cross(k, axis)
    q = cross(k, p)
    need(k2(p) > 0 and k2(q) > 0)
    return p, q


def root_box(N, m):
    need(type(N) is int and N >= 0)
    m = F(m)
    need(m > 0)
    modes, box = [], []
    for k in product(range(-N, N+1), repeat=3):
        if not half(k):
            continue
        p, q = plane_basis(k)
        modes.append((k, p, q))
        w = 1+k2(k)
        for b in (p, q):
            # floor sqrt is <= sqrt(2|b|^2), giving a safe rational cap.
            cap = m / (w*w*isqrt(2*k2(b)))
            box.extend([(-cap, cap)]*2)
    return modes, box


def geometry(N, m, modes, box):
    """Exact minimum retained H^4 energy; feasible center; squared radius."""
    m = F(m)
    lower4, diam3 = F(0), F(0)
    center = {}
    for j, (k, p, q) in enumerate(modes):
        w = 1+k2(k)
        values = []
        for i, b in enumerate((p, p, q, q)):
            lo, hi = box[4*j+i]
            c = max(lo, min(F(0), hi))
            values.append(c)
            weight = 2*k2(b)
            lower4 += weight*w**4*c*c
            diam3 += weight*w**3*max((lo-c)**2, (hi-c)**2)
        v = tuple((p[i]*values[0]+q[i]*values[2],
                   p[i]*values[1]+q[i]*values[3]) for i in range(3))
        put_pair(center, k, v)
    S = m*m-lower4
    if S < 0:
        return lower4, center, None
    return lower4, center, min(S/2, diam3+S/(1+(N+1)**2))


def signed_rate(x):
    x = F(x)
    need(x >= 0)
    # sup_{zeta>=1} (-zeta^2 + x*zeta).
    return x-1 if x <= 2 else x*x/4


def scalar_upper(e, r, c, dt):
    """Rational upper bound for y(dt), y'=c*y+r, y(0)=e.

    The scalar solution is monotone, so max(e, result) also bounds
    it over the whole block. Signed decay is preserved.
    """
    e, r, c, dt = map(F, (e, r, c, dt))
    need(e >= 0 and r >= 0 and dt > 0)
    if c == 0:
        return e+dt*r
    if c > 0:
        x = c*dt
        n = max(1, ceil(2*x))
        U = (1-x/n)**(-n)  # >= exp(x), x/n <= 1/2
        return U*e + (U-1)*r/c
    a = -c
    eq = r/a
    if e >= eq:
        # exp(-a*dt) <= 1/(1+a*dt)
        return eq+(e-eq)/(1+a*dt)
    # exp(-a*dt) >= max(0,1-a*dt); multiply by negative coefficient.
    return eq-(eq-e)*max(F(0), 1-a*dt)


def check_tube(h, R, center, e, blocks):
    """Check all segments and strict energy barriers. Return time/action."""
    need(type(blocks) is list)
    e = F(e)
    need(norm_plus_error_le(center, e, F(R)))
    current_t, current = F(0), center
    action = F(0)
    for block in blocks:
        need(type(block) is dict and set(block) == {"V","E","r","knots"})
        V, E, r = (rational(block[k]) for k in ("V","E","r"))
        need(V >= 0 and E > 0 and r >= 0 and V+E <= R)
        knots = block["knots"]
        need(type(knots) is list and len(knots) >= 2)
        start = current_t
        for i, knot in enumerate(knots):
            need(type(knot) is list and len(knot) == 2)
            t, v = rational(knot[0]), state(knot[1])
            need(norm2(v, 3) <= V*V)
            if i == 0:
                need(t == current_t and v == current)
            else:
                need(t > current_t)
                need(segment_residual_bound(current, v, t-current_t, r))
            current_t, current = t, v
        dt = current_t-start
        c = signed_rate(A*(2*V+E))
        outgoing = scalar_upper(e, r, c, dt)
        # Strict barrier: no first exit from the radius-E tube.
        need(max(e, outgoing) < E)
        action += dt*(V+E)**4
        e = outgoing
    tail = norm_plus_error_le(current, e, SMALL)
    need(tail if h == 0 else (current_t > h or tail))
    if tail:
        action += SMALL**4/2
    return current_t, action, e


def check_sector(h, m, cert):
    need(type(h) is int and h >= 0)
    m = rational(m)
    need(m > 0)
    need(type(cert) is dict and set(cert) == {"variant","N","R","nodes"})
    need(cert["variant"] == VARIANT)
    N, R, nodes = (cert[k] for k in ("N","R","nodes"))
    need(type(R) is int and R >= 1)
    need(type(nodes) is list and len(nodes) > 0)
    modes, root = root_box(N,m)
    pending = [root]
    leaves, pruned = 0, 0
    Tmax, upper = F(0), F(0)
    for node in nodes:
        need(bool(pending))
        box = pending.pop()
        need(type(node) is dict and "kind" in node)
        kind = node["kind"]
        if kind == "split":
            need(set(node) == {"kind","coord"})
            j = node["coord"]
            need(type(j) is int and 0 <= j < len(box))
            lo, hi = box[j]
            need(lo < hi)
            mid = (lo+hi)/2
            left, right = list(box), list(box)
            left[j], right[j] = (lo,mid), (mid,hi)
            pending.append(right)
            pending.append(left)
            continue
        lower, center, rad2 = geometry(N,m,modes,box)
        if kind == "exclude":
            need(set(node) == {"kind"} and lower > m*m)
            pruned += 1
        elif kind == "tube":
            need(set(node) == {"kind","radius","blocks"})
            need(rad2 is not None and lower <= m*m)
            e = rational(node["radius"])
            need(e >= 0 and rad2 <= e*e)
            T, bound, _ = check_tube(h,R,center,e,node["blocks"])
            Tmax, upper = max(Tmax,T), max(upper,bound)
            leaves += 1
        else:
            raise Invalid("unknown cover node")
    need(not pending and leaves > 0)
    result = {"variant":VARIANT,"R":R,"max_terminal_time":str(Tmax),
              "tube_leaves":leaves,"excluded_leaves":pruned}
    result["global_action_upper" if h == 0 else "horizon_action_upper"] = str(upper)
    return result


def verify(h, m, cert):
    try:
        check_sector(h,m,cert)
        return True
    except (Invalid, ValueError, ZeroDivisionError, TypeError):
        return False


def predicate(h, m, B):
    if type(h) is not int or h < 0 or type(m) is not int or m < 1:
        return False
    try:
        return verify(h,m,decode_json(decode_code(B)))
    except (Invalid, ValueError, UnicodeError, ZeroDivisionError, TypeError):
        return False


def search(h, m):
    need(type(h) is int and h >= 0 and type(m) is int and m >= 1)
    for B in count(1):
        if predicate(h,m,B):
            return B,check_sector(h,m,decode_json(decode_code(B)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode",required=True)
    ck = sub.add_parser("check")
    ck.add_argument("h",type=int)
    ck.add_argument("m",help="positive integer or exact rational radius")
    ck.add_argument("file",type=Path)
    sr = sub.add_parser("search",help="ideal exhaustive reference search")
    sr.add_argument("h",type=int)
    sr.add_argument("m",type=int)
    args = parser.parse_args()
    try:
        if args.mode == "check":
            raw = args.file.read_bytes()
            try:
                result = check_sector(args.h,args.m,decode_json(raw))
            except (Invalid,ValueError,UnicodeError,ZeroDivisionError,TypeError):
                print("REJECTED_CERTIFICATE")
                return 1
        else:
            B,result = search(args.h,args.m)
            result["B"] = str(B)
        print(json.dumps({"status":"ACCEPTED_CERTIFICATE",**result}))
        return 0
    except KeyboardInterrupt:
        print("UNKNOWN: interrupted",file=sys.stderr)
        return 130
    except Exception as exc:
        print("UNKNOWN:",type(exc).__name__,str(exc),file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
