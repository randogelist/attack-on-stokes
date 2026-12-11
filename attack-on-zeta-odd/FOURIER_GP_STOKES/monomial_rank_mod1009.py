#!/usr/bin/env python3
"""Exact modular rank certificates for the Zudilin monomial coefficient map.

All arithmetic is in F_1009. NumPy int64 is used only for modular
polynomial convolutions. The largest convolution accumulator in this
batch is below 3e8, so no machine-integer overflow is possible.

This script computes the exact local principal-part coefficients of
R_(r,1)(t), then the GP coefficient functionals on x^j, x=(t+76)^2.
It is a finite arithmetic check, not a Lean verification or a uniform
rank proof.
"""
from math import comb, factorial
import numpy as np

P = 1009

# (multiplicity budget d, expected pivot columns, expected determinant)
CERTIFICATES = {
    3:  (1, tuple(range(7)), 554),
    5:  (1, tuple(range(12)), 624),
    7:  (1, tuple(range(17)), 515),
    9:  (1, tuple(range(22)), 890),
    11: (1, tuple(range(27)), 537),
    13: (2, tuple(range(32)), 995),
    15: (2, tuple(range(37)), 350),
    17: (5, tuple(range(41)) + (105,), 166),
    19: (10, tuple(range(46)) + (236,), 806),
}

def inv(a):
    a = int(a) % P
    if a == 0:
        raise ZeroDivisionError("a local denominator is not a unit modulo 1009")
    return pow(a, P-2, P)

def mul_linear(f, c, b, degree):
    """Multiply a truncated series by c+b*epsilon."""
    g = np.zeros(degree+1, dtype=np.int64)
    g[:] = (f*c) % P
    g[1:] = (g[1:] + f[:-1]*b) % P
    return g

def div_linear(f, c):
    """Divide a truncated series by c+epsilon."""
    ci = inv(c)
    g = np.zeros_like(f)
    for j in range(len(f)):
        previous = int(g[j-1]) if j else 0
        g[j] = ((int(f[j])-previous)*ci) % P
    return g

def convolution(f, g, degree):
    # For the stated degree bounds, np.int64 convolution cannot overflow.
    return np.convolve(f, g)[:degree+1] % P

def poly_power(f, exponent, degree):
    out = np.zeros(degree+1, dtype=np.int64)
    out[0] = 1
    base = f.copy()
    e = exponent
    while e:
        if e & 1:
            out = convolution(out, base, degree)
        e >>= 1
        if e:
            base = convolution(base, base, degree)
    return out

def local_expansion(r, k):
    """Return ser,shift with epsilon^D R(-k+epsilon)=epsilon^shift*ser."""
    D = 5*r+1
    f = np.zeros(D+1, dtype=np.int64)
    f[0] = 1

    # h0+2t = 152+2(-k+epsilon)
    f = mul_linear(f, 152-2*k, 2, D)

    # The r identical zero blocks, each with denominator (45!)^2.
    zscale = inv(factorial(45)**2)
    zero_factors = list(range(1,46)) + list(range(107,152))
    for _ in range(r):
        f = (f*zscale) % P
        for a in zero_factors:
            f = mul_linear(f, a-k, 1, D)

    # Five repeated pole blocks and the exceptional direction 74.
    multiplicities = {48:r, 50:r, 53:r, 56:r, 60:r, 74:1}
    pole_order = 0
    for eta, multiplicity in multiplicities.items():
        lo, hi = eta+1, 151-eta
        contains_k = lo <= k <= hi
        if contains_k:
            pole_order += multiplicity
        block_factorial = factorial(150-2*eta) % P
        f = (f*pow(block_factorial, multiplicity, P)) % P
        for _ in range(multiplicity):
            for a in range(lo, hi+1):
                if not (contains_k and a == k):
                    f = div_linear(f, a-k)

    return f, D-pole_order

def coefficient_matrix(r, max_monomial_degree):
    """Rows s in S_r; columns Lambda_s(x^j), 0<=j<=max_monomial_degree."""
    D = 5*r+1
    M = (5*r-1)//2
    odd_s = list(range(r+2, 6*r, 2))
    local = {k:local_expansion(r,k) for k in range(49,104)}
    C = np.zeros((M,max_monomial_degree+1), dtype=np.int64)

    for row,s in enumerate(odd_s):
        i = s-r+1
        target = D-i
        zeta_binomial = comb(s-1,r-1) % P
        for j in range(max_monomial_degree+1):
            degree = 2*j
            total = 0
            for k,(series,shift) in local.items():
                index = target-shift
                if index < 0 or index > D:
                    continue
                z0 = 76-k
                value = 0
                for ell in range(min(degree,index)+1):
                    term = comb(degree,ell) % P
                    term = term*pow(z0,degree-ell,P) % P
                    term = term*int(series[index-ell]) % P
                    value = (value+term) % P
                total = (total+value) % P
            C[row,j] = zeta_binomial*total % P
    return C

def rank_and_pivots(A):
    a = A.copy().astype(np.int64) % P
    rows,cols = a.shape
    rank = 0
    pivots = []
    for j in range(cols):
        pivot = next((i for i in range(rank,rows) if int(a[i,j]) % P),None)
        if pivot is None:
            continue
        if pivot != rank:
            a[[rank,pivot]] = a[[pivot,rank]]
        scale = inv(a[rank,j])
        a[rank,:] = (a[rank,:]*scale) % P
        for i in range(rows):
            if i != rank and a[i,j]:
                factor = int(a[i,j])
                a[i,:] = (a[i,:]-factor*a[rank,:]) % P
        pivots.append(j)
        rank += 1
        if rank == rows:
            break
    return rank,tuple(pivots)

def determinant(A):
    a = A.copy().astype(np.int64) % P
    n = len(a)
    det = 1
    for j in range(n):
        pivot = next((i for i in range(j,n) if int(a[i,j]) % P),None)
        if pivot is None:
            return 0
        if pivot != j:
            a[[j,pivot]] = a[[pivot,j]]
            det = -det
        value = int(a[j,j]) % P
        det = det*value % P
        scale = inv(value)
        for i in range(j+1,n):
            factor = int(a[i,j])*scale % P
            if factor:
                a[i,j:] = (a[i,j:]-factor*a[j,j:]) % P
    return det % P

def main():
    for r,(d,expected_pivots,expected_det) in CERTIFICATES.items():
        M = (5*r-1)//2
        max_degree = 26*d
        C = coefficient_matrix(r,max_degree)
        rank,pivots = rank_and_pivots(C)
        assert rank == M, (r,rank,M)
        assert pivots == expected_pivots, (r,pivots,expected_pivots)
        det = determinant(C[:,pivots])
        assert det == expected_det, (r,det,expected_det)
        print(f"r={r:2d} M={M:2d} d={d:2d} degree={max_degree:3d} "
              f"pivots={pivots} det={det}")

if __name__ == "__main__":
    main()
