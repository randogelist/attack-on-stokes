#!/usr/bin/env python3
"""ADAPTIVE_TUBE_V1: rational Fourier box-cover and error-tube verifier.

Prepared B-Tier source. NOT executed or formally verified.
Reference cell: angular T^3, unit viscosity, normalized Haar measure.
h=0 selects a GLOBAL certificate, not a zero-length horizon.
h>=1 selects finite-horizon survival. Positive rational m is permitted
for small-data controls; the arithmetic totality theorem uses integer m.
The full residual primitives are imported from RATIONAL_PATH_V1.
No claim of practical complexity or a certificate generator.
"""
from fractions import Fraction as F
from itertools import product, count
from pathlib import Path
import argparse
import json
import sys

from frontknob_rational_t3 import (
    C, Invalid, need, rational, half, k2, project, put_pair, state,
    norm2, segment_residual_bound, decode_json, decode_code,
)

SMALL = F(1, 256)


def root_box(N, m):
    need(type(N) is int and N >= 0)
    keys = [k for k in product(range(-N, N+1), repeat=3) if half(k)]
    box = []
    for k in keys:
        cap = m / (1 + k2(k))**2
        box.extend([(-cap, cap)] * 6)
    return keys, box


def geometry(N, m, keys, box):
    """Minimum raw H^4 energy, projected center, upper squared H^3 radius.

    The coordinates describe the actual low Fourier coefficients,
    including both real and imaginary parts on the half-lattice.
    The reconstructed center need not remain in the coordinate box.
    Orthogonal projection preserves the error and norm upper bounds.
    """
    lower4, diam3 = F(0), F(0)
    center = {}
    for j, k in enumerate(keys):
        w = 1 + k2(k)
        values = []
        for lo, hi in box[6*j:6*j+6]:
            c = max(lo, min(F(0), hi))
            values.append(c)
            lower4 += 2*w**4*c*c
            diam3 += 2*w**3*max((lo-c)**2, (hi-c)**2)
        v = tuple((values[2*i], values[2*i+1]) for i in range(3))
        put_pair(center, k, project(k, v))
    remainder = m*m - lower4
    if remainder < 0:
        return lower4, center, None
    # Mean-zero gives 1+|k|^2 >= 2. Tail modes outside the
    # cube have 1+|k|^2 >= 1+(N+1)^2.
    rad2 = min(remainder/2,
               diam3 + remainder/(1+(N+1)**2))
    return lower4, center, rad2


def norm_plus_error_le(v, e, bound):
    return 0 <= e <= bound and norm2(v, 3) <= (bound-e)**2


def check_tube(h, R, center, e, blocks):
    """Return exact final certified time of one accepted leaf.

    Each block contains an arbitrary number of affine Fourier segments.
    The block's contraction test, not the segment count, controls
    propagation of the incoming error.
    """
    need(type(blocks) is list)
    need(norm_plus_error_le(center, e, F(R)))
    current_t, current = F(0), center
    for block in blocks:
        need(type(block) is dict and
             set(block) == {"V", "E", "r", "q", "knots"})
        V, E, r, q = (rational(block[k]) for k in ("V","E","r","q"))
        need(V >= 0 and E > 0 and r >= 0 and q > 0)
        need(V+E <= R)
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
        need(dt > 0 and q*q >= dt)
        need(C*q*(2*V+2*E) <= F(1, 2))
        outgoing = e + dt*r + C*q*(2*V*E+E*E)
        need(outgoing <= E)
        e = outgoing
    # Exact small-H^3 invariant-ball test; no square root computation.
    tail = norm_plus_error_le(current, e, SMALL)
    need(tail if h == 0 else (current_t > h or tail))
    return current_t


def check_sector(h, m, certificate):
    """Verify a flat preorder cover tree; return certified bounds.

    Malformed or invalid certificates raise Invalid (or a finite parse
    error). Host resource failures propagate as UNKNOWN to the caller.
    h=0 requires every nonexcluded leaf to end in the small-data ball.
    """
    need(type(h) is int and h >= 0)
    m = rational(m)
    need(m > 0)
    need(type(certificate) is dict and
         set(certificate) == {"N", "R", "nodes"})
    N, R, nodes = (certificate[k] for k in ("N","R","nodes"))
    need(type(R) is int and R >= 1)
    need(type(nodes) is list and len(nodes) > 0)
    keys, root = root_box(N, m)
    pending = [root]
    leaves, pruned = 0, 0
    Tmax = F(0)
    for node in nodes:
        need(bool(pending))
        box = pending.pop()
        need(type(node) is dict and "kind" in node)
        kind = node["kind"]
        if kind == "split":
            need(set(node) == {"kind", "coord"})
            j = node["coord"]
            need(type(j) is int and 0 <= j < len(box))
            lo, hi = box[j]
            need(lo < hi)
            mid = (lo+hi)/2
            left, right = list(box), list(box)
            left[j], right[j] = (lo, mid), (mid, hi)
            pending.append(right)
            pending.append(left)
        elif kind == "exclude":
            need(set(node) == {"kind"})
            lower, _, _ = geometry(N, m, keys, box)
            need(lower > m*m)
            pruned += 1
        elif kind == "tube":
            need(set(node) == {"kind", "radius", "blocks"})
            lower, center, rad2 = geometry(N, m, keys, box)
            need(lower <= m*m and rad2 is not None)
            e = rational(node["radius"])
            need(e >= 0 and rad2 <= e*e)
            T = check_tube(h, R, center, e, node["blocks"])
            Tmax = max(Tmax, T)
            leaves += 1
        else:
            raise Invalid("unknown cover node")
    need(not pending and leaves > 0)
    result = {"R": R, "max_terminal_time": str(Tmax),
              "tube_leaves": leaves, "excluded_leaves": pruned}
    if h == 0:
        # At unit viscosity, dot H^1^4 action is bounded by H^3^4.
        result["global_action_upper"] = str(Tmax*R**4 + SMALL**4/2)
    return result


def verify(h, m, cert):
    try:
        check_sector(h, m, cert)
        return True
    except (Invalid, ValueError, ZeroDivisionError, TypeError):
        return False


def predicate(h, m, B):
    """Decidable finite-code predicate in the ideal arithmetic model.

    The theorem's input m is an integer >=1. Host exceptions other than
    finite invalid-encoding errors are deliberately not reclassified.
    """
    if type(h) is not int or h < 0 or type(m) is not int or m < 1:
        return False
    try:
        return verify(h, m, decode_json(decode_code(B)))
    except (Invalid, ValueError, UnicodeError, ZeroDivisionError, TypeError):
        return False


def search(h, m):
    need(type(h) is int and h >= 0 and type(m) is int and m >= 1)
    for B in count(1):
        if predicate(h, m, B):
            return B, check_sector(h, m, decode_json(decode_code(B)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    ck = sub.add_parser("check")
    ck.add_argument("h", type=int)
    ck.add_argument("m", help="positive integer or exact rational string")
    ck.add_argument("file", type=Path)
    sr = sub.add_parser("search", help="exhaustive reference search; impractical")
    sr.add_argument("h", type=int)
    sr.add_argument("m", type=int)
    args = parser.parse_args()
    try:
        if args.mode == "check":
            raw = args.file.read_bytes()
            try:
                result = check_sector(args.h, args.m, decode_json(raw))
            except (Invalid, ValueError, UnicodeError, ZeroDivisionError, TypeError):
                print("REJECTED_CERTIFICATE")
                return 1
        else:
            B, result = search(args.h, args.m)
            result["B"] = str(B)
        print(json.dumps({"status": "ACCEPTED_CERTIFICATE", **result}))
        return 0
    except KeyboardInterrupt:
        print("UNKNOWN: interrupted", file=sys.stderr)
        return 130
    except Exception as exc:
        print("UNKNOWN:", type(exc).__name__, str(exc), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
