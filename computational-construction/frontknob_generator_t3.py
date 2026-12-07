#!/usr/bin/env python3
"""ADAPTIVE_GENERATOR_V1 -- candidate construction for ADAPTIVE_TUBE_V1.

Prepared, unexecuted B-Tier source. The inherited checker remains the
acceptance authority. No numerical heuristic is trusted for soundness.
The work counter bounds selected combinatorial operations, not wall
time, memory, or arbitrary-precision arithmetic cost.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import count
from math import isqrt
from pathlib import Path
import argparse
import json
import sys

from frontknob_rational_t3 import (
    C, half, k2, project, put_pair, lin, vs, nonlinear, residual,
    norm2, rational, decode_code, decode_json,
)
from frontknob_adaptive_t3 import (
    SMALL, root_box, geometry, norm_plus_error_le, check_sector, predicate,
)


class TrialFailed(Exception):
    """This finite candidate did not meet the tube/cover inequalities."""


class WorkExhausted(Exception):
    """A proposal budget was exhausted; no negative PDE conclusion."""


@dataclass(frozen=True)
class Plan:
    cover: int
    extra_modes: int
    depth: int
    R: int
    block_power: int
    mesh_power: int
    bits: int
    tail_time: int
    refinements: int
    work: int


class Budget:
    def __init__(self, work):
        self.remaining = work

    def charge(self, n=1):
        if n < 0:
            raise ValueError("negative work charge")
        if n > self.remaining:
            raise WorkExhausted("proposal work limit")
        self.remaining -= n


def ceil_dyadic(x, bits):
    x = F(x)
    n = x.numerator << bits
    return F(-(-n // x.denominator), 1 << bits)


def sqrt_up(x, bits):
    """Smallest nonnegative multiple of 2^-bits not below sqrt(x)."""
    x = F(x)
    if x < 0:
        raise ValueError("negative squared norm")
    n = x.numerator << (2*bits)
    d = x.denominator
    j = isqrt(n // d)
    if j*j*d < n:
        j += 1
    return F(j, 1 << bits)


def round_dyadic(x, bits):
    z = F(x)*(1 << bits) + F(1, 2)
    return F(z.numerator // z.denominator, 1 << bits)


def state_rows(a):
    rows = []
    for k in sorted(a):
        if half(k):
            rows.append([*k, *(str(x) for pair in a[k] for x in pair)])
    return rows


def round_state(a, bits):
    out = {}
    for k in sorted(a):
        if half(k):
            v = tuple(tuple(round_dyadic(x, bits) for x in pair)
                      for pair in a[k])
            put_pair(out, k, project(k, v))
    return out


def in_cube(k, N):
    return max(abs(x) for x in k) <= N


def imex_step(a, dt, N, bits, budget):
    # Proposal only. The retained nonlinear term is truncated here,
    # NEVER in the residual verifier.
    budget.charge(1 + len(a)**2)
    rhs = lin((1, a), (-dt, nonlinear(a)))
    b = {k: vs(1/(1+dt*k2(k)), v)
         for k, v in rhs.items() if in_cube(k, N)}
    budget.charge(1+len(b))
    return round_state(b, bits)


def bernstein_r2(a, b, dt, budget):
    # Exact upper bound on the squared H^3 residual for an affine segment.
    budget.charge(1 + 3*(len(a)+len(b))**2)
    derivative = lin((-1/dt, a), (1/dt, b))
    middle = lin((F(1,2), a), (F(1,2), b))
    r0 = residual(a, derivative)
    r2 = residual(b, derivative)
    rm = residual(middle, derivative)
    r1 = lin((2, rm), (F(-1,2), r0), (F(-1,2), r2))
    return max(norm2(r,3) for r in (r0,r1,r2))


def propose_block(t, a, e, delta, q, N, mesh_power, bits, R, budget):
    budget.charge(mesh_power+1)
    n = 1 << mesh_power
    budget.charge(n)
    dt = delta/n
    knots = [[str(t), state_rows(a)]]
    vmax2, rmax2 = norm2(a,3), F(0)
    if vmax2 > R*R:
        raise TrialFailed("initial reference norm exceeds R")
    current = a
    for j in range(n):
        b = imex_step(current, dt, N, bits, budget)
        b2 = norm2(b,3)
        if b2 > R*R:
            raise TrialFailed("reference norm exceeds R")
        vmax2 = max(vmax2, b2)
        rmax2 = max(rmax2, bernstein_r2(current,b,dt,budget))
        knots.append([str(t+(j+1)*dt), state_rows(b)])
        current = b

    V, r = sqrt_up(vmax2,bits), sqrt_up(rmax2,bits)
    pad = F(1,1 << bits)
    E = 2*(e+delta*r+pad)
    if V+E > R or C*q*(2*V+2*E) > F(1,2):
        raise TrialFailed("tube contraction or radius")
    outgoing = e+delta*r+C*q*(2*V*E+E*E)
    if outgoing > E:
        raise TrialFailed("tube inclusion")
    # The next proposal uses an upper rounding of outgoing. The checker
    # will propagate its own exact (possibly smaller) value.
    block = {"V":str(V),"E":str(E),"r":str(r),"q":str(q),"knots":knots}
    return block,current,ceil_dyadic(outgoing,bits)


def propose_tube(h, center, e, plan, budget):
    R = F(plan.R)
    if not norm_plus_error_le(center,e,R):
        raise TrialFailed("initial tube exceeds R")
    if norm_plus_error_le(center,e,SMALL):
        return []
    budget.charge(plan.block_power+1)
    q = F(1,1 << plan.block_power)
    delta = q*q
    end = F(plan.tail_time) if h == 0 else F(h)+delta
    N = plan.cover+plan.extra_modes
    t, a, blocks = F(0),center,[]
    while t < end:
        budget.charge()
        # end is a multiple of delta in this variant.
        if t+delta > end:
            raise ValueError("nonintegral validation block partition")
        last = None
        for refine in range(plan.refinements+1):
            try:
                block,b,e_next = propose_block(
                    t,a,e,delta,q,N,plan.mesh_power+refine,
                    plan.bits,R,budget)
                break
            except TrialFailed as exc:
                last = exc
        else:
            raise TrialFailed("local refinement exhausted") from last
        blocks.append(block)
        t,a,e = t+delta,b,e_next
        if norm_plus_error_le(a,e,SMALL) or (h>0 and t>h):
            return blocks
    raise TrialFailed("terminal small-data ball not certified")


def split_coordinate(keys, box):
    # Largest current H^3 coordinate-width contribution; ties by index.
    if not box:
        raise TrialFailed("no spatial coordinates to subdivide")
    def score(i):
        lo,hi = box[i]
        w = 1+k2(keys[i//6])
        return (2*w**3*(hi-lo)**2,-i)
    j = max(range(len(box)),key=score)
    if box[j][0] >= box[j][1]:
        raise TrialFailed("no positive width to subdivide")
    return j


def generate_candidate(h,m,plan):
    """Construct one finite proposal or raise a scoped failure.

    The returned object is rechecked by the independent full-sector
    verifier before any acceptance or output is allowed.
    """
    if type(h) is not int or h < 0 or F(m) <= 0:
        raise ValueError("invalid input sector")
    fields = (plan.cover,plan.extra_modes,plan.depth,plan.R,
              plan.block_power,plan.mesh_power,plan.bits,plan.tail_time,
              plan.refinements,plan.work)
    if any(type(x) is not int or x < 0 for x in fields):
        raise ValueError("invalid nonnegative integer plan")
    if min(plan.R,plan.bits,plan.tail_time,plan.work) < 1:
        raise ValueError("positive plan parameter required")

    m = F(m)
    budget = Budget(plan.work)
    budget.charge((2*plan.cover+1)**3 + plan.bits + 1)
    keys,root = root_box(plan.cover,m)
    pending,nodes = [(root,0)],[]
    while pending:
        box,depth = pending.pop()
        budget.charge(1+len(box))
        lower,center,rad2 = geometry(plan.cover,m,keys,box)
        if lower > m*m:
            nodes.append({"kind":"exclude"})
            continue
        if rad2 is None:
            raise ValueError("unexpected box geometry")
        e = sqrt_up(rad2,plan.bits)
        try:
            blocks = propose_tube(h,center,e,plan,budget)
        except TrialFailed:
            if depth >= plan.depth:
                raise TrialFailed("cover depth exhausted")
            j = split_coordinate(keys,box)
            lo,hi = box[j]
            mid = (lo+hi)/2
            left,right = list(box),list(box)
            left[j],right[j] = (lo,mid),(mid,hi)
            nodes.append({"kind":"split","coord":j})
            pending.append((right,depth+1))
            pending.append((left,depth+1))
        else:
            nodes.append({"kind":"tube","radius":str(e),"blocks":blocks})
    cert = {"N":plan.cover,"R":plan.R,"nodes":nodes}
    # Independent acceptance check; checker failure is an implementation
    # obstruction, not a failed NSE sector.
    result = check_sector(h,str(m),cert)
    return cert,result


def compositions(total,n):
    if n == 1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in compositions(total-i,n-1):
                yield (i,*rest)


def plans():
    """Fair enumeration of all finite nonnegative plan indices."""
    for shell in count():
        for v in compositions(shell,10):
            yield Plan(v[0],v[1],v[2],v[3]+1,v[4],v[5],
                       v[6]+1,v[7]+1,v[8],1 << v[9])


def hybrid(h,m,attempts=None,with_fallback=True):
    """Ideal fair partial search; each successful result is verified.

    The fallback checks one natural certificate code per round.
    Fixed resource limits or bounded attempts can prevent success.
    It is intentionally not an efficient exhaustive search.
    """
    if type(m) is not int or m < 1:
        raise ValueError("hybrid requires integer sector m>=1")
    for B,plan in enumerate(plans(),1):
        if attempts is not None and B > attempts:
            return None
        try:
            cert,result = generate_candidate(h,m,plan)
        except (TrialFailed,WorkExhausted):
            pass
        else:
            return cert,result,"structured"
        if with_fallback and predicate(h,m,B):
            cert = decode_json(decode_code(B))
            return cert,check_sector(h,m,cert),"exhaustive"
    raise AssertionError("unreachable in ideal infinite enumeration")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode",required=True)
    one = sub.add_parser("generate",help="one bounded structured proposal")
    one.add_argument("h",type=int)
    one.add_argument("m",help="integer or rational sector radius")
    one.add_argument("output",type=Path)
    one.add_argument("--cover",type=int,default=0)
    one.add_argument("--extra-modes",type=int,default=1)
    one.add_argument("--depth",type=int,default=0)
    one.add_argument("--R",type=int,default=2)
    one.add_argument("--block-power",type=int,default=12)
    one.add_argument("--mesh-power",type=int,default=0)
    one.add_argument("--bits",type=int,default=32)
    one.add_argument("--tail-time",type=int,default=1)
    one.add_argument("--refinements",type=int,default=2)
    one.add_argument("--work",type=int,default=10000)
    search = sub.add_parser("search",help="ideal fair search; impractical")
    search.add_argument("h",type=int)
    search.add_argument("m",type=int)
    search.add_argument("output",type=Path)
    search.add_argument("--attempts",type=int)
    search.add_argument("--structured-only",action="store_true")
    args = parser.parse_args()
    try:
        if args.output.exists():
            raise FileExistsError("certificate destination already exists")
        if args.mode == "generate":
            plan = Plan(args.cover,args.extra_modes,args.depth,args.R,
                        args.block_power,args.mesh_power,args.bits,
                        args.tail_time,args.refinements,args.work)
            cert,result = generate_candidate(args.h,rational(args.m),plan)
            route = "structured"
        else:
            out = hybrid(args.h,args.m,args.attempts,not args.structured_only)
            if out is None:
                print("UNKNOWN: search attempts exhausted",file=sys.stderr)
                return 2
            cert,result,route = out
        # The independent checker has accepted the object. Preserve the
        # exact rational JSON schema and do not overwrite existing files.
        with args.output.open("x",encoding="utf-8") as f:
            json.dump(cert,f,indent=2)
            f.write("\n")
        # Read-back check of the actual persisted payload, not just memory.
        raw = args.output.read_bytes()
        result = check_sector(args.h,str(args.m),decode_json(raw))
        print(json.dumps({"status":"ACCEPTED_CERTIFICATE","route":route,
                          "path":str(args.output),**result}))
        return 0
    except KeyboardInterrupt:
        print("UNKNOWN: interrupted",file=sys.stderr)
        return 130
    except Exception as exc:
        print("UNKNOWN:",type(exc).__name__,str(exc),file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
