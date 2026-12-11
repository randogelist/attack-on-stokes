#!/usr/bin/env python3
"""Exact modular rank certificates for the Zudilin monomial coefficient map.

Requires NumPy. Every operation is integer arithmetic modulo 10007.
The int64 convolution bounds for the recorded range r<=47 are below 2^63.
No floating-point approximation enters the coefficient matrix or determinant.
"""
from math import comb, factorial
import numpy as np

P = 10007
CERTS = {
    3: 6831, 5: 6679, 7: 3961, 9: 7083, 11: 9416,
    13: 9457, 15: 8537, 17: 3964, 19: 7927, 21: 8857,
    23: 7118, 25: 9540, 27: 6326, 29: 8252, 31: 846,
    33: 4960, 35: 96, 37: 4220, 39: 8761,
    41: 90, 43: 4586, 45: 1204, 47: 91,
}

def is_prime(n):
    if n < 2:
        return False
    return all(n % d for d in range(2, int(n**0.5) + 1))

def inv(a):
    a = int(a) % P
    if a == 0:
        raise ZeroDivisionError("denominator is not a unit modulo 10007")
    return pow(a, P-2, P)

def mul_linear(f, c, b):
    """Multiply a truncated series by c+b*epsilon."""
    g = (f*c) % P
    g = g.copy()
    g[1:] = (g[1:] + f[:-1]*b) % P
    return g

def div_linear(f, c):
    """Divide a truncated series by c+epsilon."""
    ci = inv(c)
    g = np.zeros_like(f)
    for j in range(len(f)):
        g[j] = ((int(f[j]) - (int(g[j-1]) if j else 0))*ci) % P
    return g

def conv(f, g, D):
    return np.convolve(f, g)[:D+1] % P

def power(f, e, D):
    out = np.zeros(D+1, dtype=np.int64)
    out[0] = 1
    base = f.copy()
    while e:
        if e & 1:
            out = conv(out, base, D)
        e >>= 1
        if e:
            base = conv(base, base, D)
    return out

def local_base_series(r):
    """epsilon^(5r+1) R_base(-k+epsilon), for k=49,...,103."""
    order = 5*r+1
    D = order-1
    zscalar = inv(factorial(45)**2)
    counts = {48:r, 50:r, 53:r, 56:r, 60:r, 74:1}
    data = {}

    for k in range(49,104):
        numerator = np.zeros(D+1, dtype=np.int64)
        numerator[0] = 1
        numerator = mul_linear(numerator, 152-2*k, 2)

        for _ in range(r):
            numerator = (numerator*zscalar) % P
            for i in list(range(1,46)) + list(range(107,152)):
                numerator = mul_linear(numerator, i-k, 1)

        pole_factors = {}
        for eta in range(48,75):
            f = np.zeros(D+1, dtype=np.int64)
            f[0] = factorial(150-2*eta) % P
            lo, hi = eta+1, 151-eta
            contains = int(lo <= k <= hi)
            for i in range(lo,hi+1):
                if i != k:
                    f = div_linear(f, i-k)
            pole_factors[eta] = (contains, f)

        pole_order = sum(m*pole_factors[eta][0] for eta,m in counts.items())
        series = numerator.copy()
        for eta,m in counts.items():
            series = conv(series, power(pole_factors[eta][1],m,D),D)
        data[k] = (series, order-pole_order)

    return data

def monomial_matrix(r):
    """C_r[s,j]=Lambda_s(x^j), columns j=0,...,M_r-1."""
    order = 5*r+1
    M = (5*r-1)//2
    odd_s = list(range(r+2,6*r,2))
    local = local_base_series(r)
    C = [[0]*M for _ in range(M)]

    for row,s in enumerate(odd_s):
        i = s-r+1
        target = order-i
        choose = comb(s-1,r-1) % P
        for col in range(M):
            degree = 2*col
            total = 0
            for k,(series,shift) in local.items():
                top = target-shift
                if top < 0:
                    continue
                z0 = 76-k
                for ell in range(min(degree,top)+1):
                    term = comb(degree,ell) % P
                    term = term*pow(z0 % P,degree-ell,P) % P
                    total = (total+term*int(series[top-ell])) % P
            C[row][col] = choose*total % P
    return C

def determinant(A):
    a = [row[:] for row in A]
    n = len(a)
    det = 1
    for j in range(n):
        pivot = next((i for i in range(j,n) if a[i][j] % P),None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j],a[pivot] = a[pivot],a[j]
            det = -det
        v = a[j][j] % P
        det = det*v % P
        vi = inv(v)
        for i in range(j+1,n):
            factor = a[i][j]*vi % P
            for t in range(j,n):
                a[i][t] = (a[i][t]-factor*a[j][t]) % P
    return det % P

def main():
    assert is_prime(P)
    for r,expected in CERTS.items():
        C = monomial_matrix(r)
        actual = determinant(C)
        assert actual == expected, (r,actual,expected)
        M = (5*r-1)//2
        d = (M-1+25)//26
        print(f"r={r:2d} M={M:3d} d={d:2d} det mod {P}={actual}")

if __name__ == "__main__":
    main()
