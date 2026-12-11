#!/usr/bin/env python3
"""Compute the exact primitive normalizer d_h of the Release O zeta(7) pencil.

Usage: python release_o_bernoulli_hankel.py [h ...] [--coefficients]
Without arguments the script checks h=8,12,16,24,32. Python 3.9+ standard
library only. A complete prime factorization and its decimal digit count are
exact; the displayed log(d_h)/h^2 is a floating-point summary.

K=h+3, z_j=-j^2, D(t)=product(t-z_j). The formal moment of 1/(t-z_j)
is j^6 X+u_j, with u_j=-j^6 H_j^(7)-1/6+1/(2j). Polynomial moments
are m_e=(-1)^e B_(2e+2) (2e+3)...(2e+7)/720. The determinant Delta_h(X)
is built from I_X(t^(i+j)/D) for 0<=i,j<h. No numerical zeta value is used.

If E(z)=product_j(1+j^2 z)=sum e_i z^i and 1/E(z)=sum b_i z^i, the
matrix of X coefficients satisfies A J = -T_b (J reverses the columns;
T_b is lower triangular Toeplitz). Indeed the sum of the simple residues
of t^(n+3)/D is [t^-1]t^(n+3)/D, and j^6=-z_j^3. Hence -A^-1=J T_e.
If B is the constant matrix, Delta_h=det(A)*charpoly(J T_e B), and
det(A)=(-1)^(h(h+1)/2). This avoids a rational polynomial determinant.
The implementation checks the original pencil separately using direct
residue sums for A and Bareiss integer determinants.
"""

import argparse
from fractions import Fraction
from math import comb, gcd, isqrt, lcm, log, prod


EXPECTED = {
    8: {2:147, 3:75, 5:49, 7:37, 11:1},
    32: {2:884, 3:524, 5:319, 7:216, 11:204, 13:191,
         17:155, 19:145, 23:109, 29:55, 31:37},
}


def bernoulli_table(n):
    values = [Fraction(1)]
    for j in range(1, n+1):
        values.append(-sum(comb(j+1,i)*b for i,b in enumerate(values))/(j+1))
    return values


def polynomial_moments(count):
    if not count:
        return []
    bernoulli = bernoulli_table(2*count)
    return [(-1)**e * bernoulli[2*e+2] * prod(range(2*e+3,2*e+8)) / 720
            for e in range(count)]


def integer_charpoly(matrix):
    """Monic characteristic polynomial in descending order (Berkowitz)."""
    n = len(matrix)
    coefficients = [1]
    for start in range(n-1,-1,-1):
        size = n-start
        # Partition the current block as [[a,row],[column,smaller]].
        # Its Berkowitz Toeplitz multiplier has first column
        # 1,-a,-row*column,-row*smaller*column, ...
        column_entries = [1,-matrix[start][start]]
        if size > 1:
            row = matrix[start][start+1:]
            smaller = [r[start+1:] for r in matrix[start+1:]]
            vector = [r[start] for r in matrix[start+1:]]
            for i in range(size-1):
                column_entries.append(-sum(a*b for a,b in zip(row,vector)))
                if i < size-2:
                    vector = [sum(a*b for a,b in zip(r,vector)) for r in smaller]
        coefficients = [
            sum(column_entries[j-i]*coefficients[i]
                for i in range(min(j,len(coefficients)-1)+1))
            for j in range(size+1)]
    return coefficients


def bareiss(matrix):
    """Exact determinant, including zero pivots and row exchanges."""
    data = [row[:] for row in matrix]
    sign, previous = 1, 1
    for j in range(len(data)-1):
        if data[j][j] == 0:
            pivot_row = next((i for i in range(j+1,len(data)) if data[i][j]),None)
            if pivot_row is None:
                return 0
            data[j],data[pivot_row] = data[pivot_row],data[j]
            sign *= -1
        pivot = data[j][j]
        for i in range(j+1,len(data)):
            for k in range(j+1,len(data)):
                value,remainder = divmod(pivot*data[i][k]-data[i][j]*data[j][k],previous)
                if remainder:
                    raise ArithmeticError("Bareiss division was not exact")
                data[i][k] = value
        previous = pivot
    return sign*data[-1][-1]


def construct(h):
    K = h+3
    nodes = [-j*j for j in range(1,K+1)]
    elementary = [1]+[0]*h
    for node in nodes:
        for i in range(h,0,-1):
            elementary[i] -= node*elementary[i-1]
    inverse = [1]
    for n in range(1,h):
        inverse.append(-sum(elementary[i]*inverse[n-i] for i in range(1,n+1)))
    moments = polynomial_moments(max(0,2*h-1-K))
    constant = [sum((inverse[i]*moments[n-K-i] for i in range(n-K+1)),Fraction(0))
                for n in range(2*h-1)]
    slope = [Fraction(0)]*len(constant)
    harmonic = Fraction(0)
    for j,node in enumerate(nodes,1):
        harmonic += Fraction(1,j**7)
        derivative = prod(node-other for other in nodes if other != node)
        const_residue = (-j**6*harmonic-Fraction(1,6)+Fraction(1,2*j))/derivative
        slope_residue = Fraction(j**6,derivative)
        for n in range(len(constant)):
            constant[n] += const_residue
            slope[n] += slope_residue
            const_residue *= node
            slope_residue *= node
    expected_slope = [0 if n<h-1 else -inverse[n-h+1] for n in range(2*h-1)]
    if slope != expected_slope:
        raise ArithmeticError("Direct pole residues disagree with the reverse-triangular X coefficient")
    scale = lcm(*(c.denominator for c in constant))
    integers = [c.numerator*(scale//c.denominator) for c in constant]
    matrix = [[sum(elementary[v]*integers[h-1-i-v+j] for v in range(h-i))
               for j in range(h)] for i in range(h)]
    return scale, integers, expected_slope, matrix


def factor_over_support(n,K):
    # Each candidate prime is removed completely before going on. The
    # leftover check verifies the stated support and reconstruction.
    remaining = n
    factors = {}
    for p in range(2,max(5,K)+1):
        if any(p%v==0 for v in range(2,isqrt(p)+1)):
            continue
        while remaining%p==0:
            remaining //= p
            factors[p] = factors.get(p,0)+1
    if remaining != 1 or prod(p**a for p,a in factors.items()) != n:
        raise ArithmeticError("Incomplete denominator factorization")
    return factors


def decimal_digits(n):
    # Integer comparisons are reliable even at powers of ten and avoid
    # dependence on Python's integer-to-string size limit for large n.
    digits = max(1,int((n.bit_length()-1)*0.30103)+1)
    while n >= 10**digits:
        digits += 1
    while n < 10**(digits-1):
        digits -= 1
    return digits


def verify(h, print_coefficients):
    scale,constant,slope,matrix = construct(h)
    characteristic = integer_charpoly(matrix)
    sign = (-1)**(h*(h+1)//2)
    coeffs = [Fraction(sign*c,scale**j) for j,c in enumerate(characteristic)]
    d = lcm(*(c.denominator for c in coeffs))
    primitive = [c.numerator*(d//c.denominator) for c in coeffs]
    if gcd(*primitive) != 1 or abs(primitive[0]) != d:
        raise ArithmeticError("Invalid primitive normalization")
    # At small sizes, h+1 point checks certify the entire determinant
    # polynomial independently of the characteristic-polynomial reduction.
    # The larger sanity checks are finite supplements to the exact algorithm.
    points = range(h+1) if h <= 8 else (0,1)
    for x in points:
        det = bareiss([[constant[i+j]+scale*x*slope[i+j] for j in range(h)] for i in range(h)])
        evaluation = 0
        for coefficient in characteristic:
            evaluation = evaluation*(scale*x)+coefficient
        if det != sign*evaluation:
            raise ArithmeticError("Direct integer pencil determinant does not agree")
    factors = factor_over_support(d,h+3)
    if h in EXPECTED and factors != EXPECTED[h]:
        raise ArithmeticError(f"Mismatch with the h={h} reference factorization")
    representation = " ".join(f"{p}^{a}" for p,a in factors.items())
    print(f"h={h}  digits={decimal_digits(d)}  log(d)/h^2={log(d)/h**2:.10f}")
    print("d_h =", representation)
    if print_coefficients:
        try:
            print("Descending primitive coefficients:", ", ".join(map(str,primitive)))
        except ValueError as exc:
            raise SystemExit("For very large coefficient displays, set PYTHONINTMAXSTRDIGITS=0.") from exc


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("h",nargs="*",type=int,default=[8,12,16,24,32])
    parser.add_argument("--coefficients",action="store_true")
    args = parser.parse_args()
    if any(h<1 for h in args.h):
        parser.error("All dimensions must be positive")
    for h in args.h:
        verify(h,args.coefficients)
