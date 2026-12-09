"""Optional finite rational regression for the fixed Apéry-only kernel.
No Lean/Lake/kernel work. Finite checks do not prove AZ07.
Prepared; no execution receipt is supplied.
"""
from fractions import Fraction
from math import comb, gcd, isqrt, log
import argparse

def coefficients(n):
    h = {s: [Fraction(0)] for s in (1, 4, 5)}
    for j in range(1, 3*n+1):
        for s in h:
            h[s].append(h[s][-1] + Fraction(1, j**s))
    aa = []
    bb = []
    for j in range(2*n+1):
        a = comb(2*n,j)**2 * comb(n+j,n)**4
        b = a * (6*h[1][j] - 4*h[1][n+j] - 2*h[1][2*n-j])
        aa.append(a)
        bb.append(b)
    assert sum(bb) == 0, "pole cancellation"
    A = sum(aa)
    B = sum((a*h[5][j]+bb[j]*h[4][j]/4 for j,a in enumerate(aa)), Fraction(0))
    return A,B

def prime(p):
    return p >= 2 and all(p % k for k in range(2,isqrt(p)+1))

def mod_p(x,p):
    x=Fraction(x)
    assert x.denominator % p
    return x.numerator * pow(x.denominator,-1,p) % p

def inspect(n):
    A,B = coefficients(n)
    d,b=B.denominator,B.numerator
    g=gcd(d*A,abs(b))
    m=Fraction(d,g)
    a_int,b_int=d*A//g,b//g
    assert m*A == a_int and m*B == b_int
    assert gcd(abs(a_int),abs(b_int)) == 1
    p=2*n-1
    result="not a prime-index regression"
    if p>97 and prime(p):
        assert A%p == mod_p(Fraction(97,8),p)
        assert mod_p(p**5*B,p) == mod_p(Fraction(291,32),p)
        assert (B/A).denominator % p**5 == 0
        result="prime-index congruences verified at this n"
    print(f"n={n}  log(M)/n={(log(d)-log(g))/n:.12f}  {result}")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("n", nargs="+", type=int)
    args=parser.parse_args()
    for n in args.n:
        if n<1:
            raise SystemExit("SAFE_STOP: n must be positive")
        inspect(n)
    print("FINITE_REGRESSION_COMPLETE; NOT ASYMPTOTIC OR LEAN EVIDENCE")
