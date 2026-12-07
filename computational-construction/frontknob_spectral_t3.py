#!/usr/bin/env python3
"""SPECTRAL_SOLENOIDAL_V1: full-space rational numerical-range validation.

Prepared B-Tier source, not executed or formally verified.
Angular T^3, viscosity one, normalized Haar measure, H^3 metric.
All spectral certificates control the infinite Fourier tail.
The optional scalar fallback is the unchanged dissipative inequality.
"""
from fractions import Fraction as F
from itertools import product, count
from pathlib import Path
import argparse
import json
import sys

from frontknob_rational_t3 import (
    Invalid, need, rational, half, k2, put_pair, lin, vs, nonlinear,
    state, norm2, segment_residual_bound, decode_json, decode_code,
)
from frontknob_dissipative_t3 import (
    A, plane_basis, root_box, geometry, signed_rate, scalar_upper,
)
from frontknob_adaptive_t3 import SMALL, norm_plus_error_le

VARIANT = "SPECTRAL_SOLENOIDAL_V1"


def commutator_bound(v):
    """Rational upper bound for the full symmetric convection form.

    Replace Euclidean lengths by coordinate l1 lengths, and complex
    vector moduli by sums of absolute real and imaginary parts.
    Sum over the FULL Fourier lattice represented by v.
    """
    B = F(0)
    for k, z in v.items():
        p = sum(abs(i) for i in k)
        amp = sum(abs(x)+abs(y) for x,y in z)
        B += p*(1+p)**2*(4+p)*amp
    return B


def inner(a,b):
    # Real H^3 inner product in the actual, non-normalized rational basis.
    out = F(0)
    for k,v in a.items():
        if k in b:
            w = b[k]
            out += (1+k2(k))**3 * sum(
                x*r+y*s for (x,y),(r,s) in zip(v,w))
    return out


def shell_basis(lo, hi):
    """Orthogonal real solenoidal modes for lo<|k|_infty<=hi."""
    need(type(lo) is int and type(hi) is int and 0 <= lo <= hi)
    result = []
    for k in product(range(-hi,hi+1),repeat=3):
        if not half(k) or max(abs(j) for j in k)<=lo:
            continue
        p,q = plane_basis(k)
        for b in (p,q):
            for imaginary in (False,True):
                f = {}
                z = tuple((F(0),F(x)) if imaginary else (F(x),F(0))
                          for x in b)
                put_pair(f,k,z)
                result.append(f)
    return result


def linear_image(v, f, eta, Nv=None):
    """(1-theta) Delta f - derivative of the full NSE nonlinearity."""
    eta = F(eta)
    if Nv is None:
        Nv = nonlinear(v)
    # Exact polarization, NOT a difference quotient or truncated residual.
    derivative = lin((1,nonlinear(lin((1,v),(1,f)))),
                     (-1,Nv),(-1,nonlinear(f)))
    lap = {k:vs(-eta*k2(k),z) for k,z in f.items()}
    return lin((1,lap),(-1,derivative))


def symmetric_entry(f,g,Lf,Lg):
    return (inner(f,Lg)+inner(g,Lf))/2


def psd(matrix):
    """Exact symmetric elimination, allowing semidefinite zero pivots."""
    n = len(matrix)
    if any(len(row)!=n for row in matrix):
        return False
    M = [[F(x) for x in row] for row in matrix]
    if any(M[i][j]!=M[j][i] for i in range(n) for j in range(i)):
        return False
    for k in range(n):
        p = M[k][k]
        if p < 0:
            return False
        if p == 0:
            if any(M[k][j]!=0 for j in range(k+1,n)):
                return False
            continue
        # Schur complement of the positive pivot. The pivot row and
        # column remain unchanged while the trailing block is updated.
        for i in range(k+1,n):
            for j in range(i,n):
                z = M[i][j]-M[i][k]*M[k][j]/p
                M[i][j] = M[j][i] = z
    return True


def certify_bound(v,theta,lam,method,cutoff=None):
    """Certify q_v(w)<=lam ||w||_H^2 for ALL solenoidal H^4 errors.

    method='commutator': cheap global Poincare/commutator bound.
    method='uniform': exact low matrix, norm-bounded cross coupling.
    method='schur': exact low matrix and exact finite boundary coupling.
    """
    theta,lam = F(theta),F(lam)
    need(0 < theta < 1)
    eta = 1-theta
    B = commutator_bound(v)
    if method == "commutator":
        need(cutoff is None)
        return lam >= B-eta
    need(method in ("uniform","schur"))
    need(type(cutoff) is int and cutoff>=1)
    N = cutoff
    tail = B-eta*(N+1)**2
    if lam <= tail:
        return False
    denom = lam-tail
    low = shell_basis(0,N)
    G = [norm2(f,3) for f in low]
    Nv = nonlinear(v)
    images = [linear_image(v,f,eta,Nv) for f in low]
    n = len(low)
    M = [[(lam*G[i] if i==j else F(0))-
          symmetric_entry(low[i],low[j],images[i],images[j])
          for j in range(n)] for i in range(n)]
    if method == "uniform":
        penalty = B*B/denom
        for i in range(n):
            M[i][i] -= penalty*G[i]
        return psd(M)

    # Linear convolution with v connects a low mode only to the
    # finite shell up to N+support_radius(v). The symmetric coupling
    # to every more distant omitted mode is exactly zero.
    support = max((max(abs(j) for j in k) for k in v),default=0)
    high = shell_basis(N,N+support)
    for g in high:
        Lg = linear_image(v,g,eta,Nv)
        Gg = norm2(g,3)
        column = [symmetric_entry(f,g,Lf,Lg)
                  for f,Lf in zip(low,images)]
        factor = 1/(denom*Gg)
        for i in range(n):
            for j in range(i,n):
                M[i][j] -= factor*column[i]*column[j]
                M[j][i] = M[i][j]
    return psd(M)


def block_rate(V,E,knots,spectral=None):
    """Verify optional common rate at every affine knot."""
    V,E = F(V),F(E)
    baseline = signed_rate(A*(2*V+E))
    if spectral is None:
        return baseline
    need(type(spectral) is dict)
    method = spectral.get("method")
    expected = {"method","theta","lambda"}
    if method in ("uniform","schur"):
        expected.add("cutoff")
    need(set(spectral)==expected)
    theta,lam = rational(spectral["theta"]),rational(spectral["lambda"])
    cutoff = spectral.get("cutoff")
    need(0<theta<1)
    for v in knots:
        need(certify_bound(v,theta,lam,method,cutoff))
    # Convexity/affineness in the reference v controls whole segments.
    rate = lam+theta*signed_rate(A*E/theta)
    return min(baseline,rate)


def check_tube(h,R,center,e,blocks):
    need(type(blocks) is list)
    e = F(e)
    need(norm_plus_error_le(center,e,F(R)))
    current_t,current,action = F(0),center,F(0)
    for block in blocks:
        need(type(block) is dict and
             set(block) in ({"V","E","r","knots"},
                            {"V","E","r","knots","spectral"}))
        V,E,r = (rational(block[k]) for k in ("V","E","r"))
        need(V>=0 and E>0 and r>=0 and V+E<=R)
        raw = block["knots"]
        need(type(raw) is list and len(raw)>=2)
        start,knots = current_t,[]
        for i,knot in enumerate(raw):
            need(type(knot) is list and len(knot)==2)
            t,v = rational(knot[0]),state(knot[1])
            need(norm2(v,3)<=V*V)
            if i==0:
                need(t==current_t and v==current)
            else:
                need(t>current_t)
                need(segment_residual_bound(current,v,t-current_t,r))
            current_t,current = t,v
            knots.append(v)
        dt = current_t-start
        if "spectral" in block:
            need(type(block["spectral"]) is dict)
        c = block_rate(V,E,knots,block.get("spectral"))
        out = scalar_upper(e,r,c,dt)
        need(max(e,out)<E)
        action += dt*(V+E)**4
        e = out
    tail = norm_plus_error_le(current,e,SMALL)
    need(tail if h==0 else (current_t>h or tail))
    if tail:
        action += SMALL**4/2
    return current_t,action,e


def check_sector(h,m,cert):
    need(type(h) is int and h>=0)
    m = rational(m)
    need(m>0)
    need(type(cert) is dict and set(cert)=={"variant","N","R","nodes"})
    need(cert["variant"]==VARIANT)
    N,R,nodes = (cert[k] for k in ("N","R","nodes"))
    need(type(R) is int and R>=1)
    need(type(nodes) is list and len(nodes)>0)
    modes,root = root_box(N,m)
    pending = [root]
    leaves,pruned,Tmax,upper = 0,0,F(0),F(0)
    for node in nodes:
        need(bool(pending))
        box = pending.pop()
        need(type(node) is dict and "kind" in node)
        kind = node["kind"]
        if kind=="split":
            need(set(node)=={"kind","coord"})
            j = node["coord"]
            need(type(j) is int and 0<=j<len(box))
            lo,hi = box[j]
            need(lo<hi)
            mid = (lo+hi)/2
            left,right = list(box),list(box)
            left[j],right[j] = (lo,mid),(mid,hi)
            pending.append(right)
            pending.append(left)
            continue
        lower,center,rad2 = geometry(N,m,modes,box)
        if kind=="exclude":
            need(set(node)=={"kind"} and lower>m*m)
            pruned += 1
        elif kind=="tube":
            need(set(node)=={"kind","radius","blocks"})
            need(rad2 is not None and lower<=m*m)
            e = rational(node["radius"])
            need(e>=0 and rad2<=e*e)
            T,bound,_ = check_tube(h,R,center,e,node["blocks"])
            Tmax,upper = max(Tmax,T),max(upper,bound)
            leaves += 1
        else:
            raise Invalid("unknown cover node")
    need(not pending and leaves>0)
    out = {"variant":VARIANT,"R":R,"max_terminal_time":str(Tmax),
           "tube_leaves":leaves,"excluded_leaves":pruned}
    out["global_action_upper" if h==0 else "horizon_action_upper"] = str(upper)
    return out


def verify(h,m,cert):
    try:
        check_sector(h,m,cert)
        return True
    except (Invalid,ValueError,TypeError,ZeroDivisionError):
        return False


def predicate(h,m,B):
    if type(h) is not int or h<0 or type(m) is not int or m<1:
        return False
    try:
        return verify(h,m,decode_json(decode_code(B)))
    except (Invalid,ValueError,TypeError,UnicodeError,ZeroDivisionError):
        return False


def search(h,m):
    need(type(h) is int and h>=0 and type(m) is int and m>=1)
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
    sr = sub.add_parser("search",help="impractical exhaustive reference search")
    sr.add_argument("h",type=int)
    sr.add_argument("m",type=int)
    args = parser.parse_args()
    try:
        if args.mode=="check":
            raw = args.file.read_bytes()
            try:
                result = check_sector(args.h,args.m,decode_json(raw))
            except (Invalid,ValueError,TypeError,UnicodeError,ZeroDivisionError):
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


if __name__=="__main__":
    raise SystemExit(main())
