#!/usr/bin/env python3
"""Verify a rational contour majorant for the nine-endpoint Pearson zeta(7) family.

All verification uses Python integers and fractions. The rational mass table
is a witness and needs no optimization software to replay. Refer to Davidson
arXiv:2612.06858v1, (2.24)–(2.26). M=100n, C=39/40, eta=1/2, z=1+(1/2+i)y,
Z=z^2 and cutoff tau=1/64. For site h=j/40 the center is Z(h). The s knots
are i*C/20. At each knot the mass vector is s times its listed row /10000.
Interpolate the masses and the resulting scalar majorant affinely in s.
"""

from fractions import Fraction as F
from functools import lru_cache


ROWS = [
    (), (10000,), (6692,3308), (4060,5152,788), (4004,3415,2473,108),
    (3486,2973,2587,954), (2574,3560,1720,1764,382),
    (2580,2739,2113,1329,1127,112), (2324,2584,1933,1428,1073,658),
    (1957,2719,1549,1646,870,982,277), (2009,2176,1799,1282,1156,750,715,113),
    (1729,2314,1472,1460,943,983,553,538,8), (1616,2194,1395,1417,919,994,582,635,248),
    (1654,1834,1551,1162,1086,806,764,501,526,116),
    (1445,1966,1285,1306,887,960,620,689,383,409,50),
    (1482,1672,1415,1094,1020,797,759,571,538,355,297),
    (1415,1592,1365,1051,998,776,759,571,560,373,408,132),
    (1254,1706,1151,1167,831,894,624,692,457,516,298,326,84),
    (1291,1471,1259,992,937,753,731,579,567,430,415,275,266,34),
    (1170,1544,1099,1069,813,830,633,656,492,510,366,371,235,207,5),
    (1115,1506,1047,1050,780,823,611,661,480,527,364,402,251,269,114),
]
C = F(39, 40)
SCALE = 10**10
T = 1000  # y and x coordinates below are integers in these units
STEPS = 12


def ceil(x):
    return -(-x.numerator // x.denominator)


def mantissa_log_bounds(a, b):
    """Bounds for SCALE*log(a/b) when 1<=a/b<=2."""
    numer, denom = a - b, a + b
    pow_num, pow_den = numer, denom
    step_num, step_den = numer*numer, denom*denom
    low = 0
    for j in range(STEPS):
        low += (2*SCALE*pow_num) // ((2*j+1)*pow_den)
        pow_num *= step_num
        pow_den *= step_den
    # Each floor loses <1. The tail of 2*atanh(t), t<=1/3, loses
    # at most 2*SCALE*(1/3)^(2*STEPS+1)/((2*STEPS+1)*(1-1/9)) < 1.
    return low, low + STEPS + 1


LOG2_LOW, LOG2_HIGH = mantissa_log_bounds(2, 1)


@lru_cache(maxsize=8192)
def ln_bounds(a, b):
    """Outward integer bounds for SCALE*log(a/b) after dyadic reduction."""
    if a <= 0 or b <= 0:
        raise ArithmeticError("Logarithm argument is not positive")
    e = a.bit_length() - b.bit_length()
    if e >= 0:
        b <<= e
    else:
        a <<= -e
    if a < b:
        a <<= 1
        e -= 1
    low, high = mantissa_log_bounds(a, b)
    if e >= 0:
        return low + e*LOG2_LOW, high + e*LOG2_HIGH
    return low + e*LOG2_HIGH, high + e*LOG2_LOW


def squared_norm_numerator(y, x):
    return (2*T + y + 2*x)**2 + (2*y)**2


def base_upper(l, u):
    # G=S+5*(two outer shell integrals)-4*(central interval integral).
    # log|z+x| is increasing in y and x on the integration rectangles.
    # Use right-endpoint rectangles of length 1/1000 for both shell integrals.
    x_shell = list(range(-999, -989)) + list(range(991, 1001))
    denom = (2*T)**2
    shell = sum(ln_bounds(squared_norm_numerator(u,x),denom)[1] for x in x_shell)
    # Central interval [-1/2,1/2]: composite midpoint rule with 25 cells.
    # |d^2/dx^2 log|z+x||<=1/|z+x|^2<=4, so the error is <=1/(6*25^2).
    central = sum(ln_bounds(squared_norm_numerator(l,x),denom)[0]
                  for x in range(-480, 481, 40))
    S_high = -F(39, 10)*SCALE + F(ln_bounds(10,1)[1], 5)
    result = (S_high + F(5*shell,2*T) - F(4*central,2*25)
              + F(4*SCALE,6*25**2) - F(2*314159*l*SCALE,100000*T))
    return ceil(result)


def kernel_upper(l, u, h):
    # For |Z(y)-Z(h)|^2 use
    # (1+eta^2)(y-h)^2 * ((2+eta(y+h))^2+(y+h)^2).
    # For |Z(y)-conj(Z(h))|^2 use the product of the squared norms
    # of z(y)-conj(z(h)) and z(y)+conj(z(h)).
    delta = max(abs(l-h), abs(u-h))
    total = u + h
    denom = 16*T**4
    N1 = 5*delta**2*((4*T+total)**2 + 4*total**2)
    N2 = (delta**2 + 4*total**2)*((4*T+total)**2 + 4*delta**2)
    cutoff_log = ln_bounds(1,64**2)[1]
    logs = [cutoff_log if 64**2*n <= denom else ln_bounds(n,denom)[1]
            for n in (N1,N2)]
    return ceil(F(sum(logs),2))


def main():
    if len(ROWS) != 21 or any(sum(row)!=10000 or min(row)<0 for row in ROWS[1:]):
        raise ArithmeticError("Invalid mass row")
    if not 18*SCALE < 8*(2*STEPS+1)*3**(2*STEPS+1):
        raise ArithmeticError("Invalid logarithm tail budget")
    # Verify 3.14159<pi from Machin's identity, with alternating Taylor bounds.
    atan_lower = sum((-1)**j*F(1,(2*j+1)*5**(2*j+1)) for j in range(4))
    if 16*atan_lower-4*F(1,239) <= F(314159,100000):
        raise ArithmeticError("Invalid pi lower bound")
    sites = max(map(len, ROWS))
    if sites-1 > 16:
        raise ArithmeticError("Tail proof assumes h<=2/5")
    # For y>=2, R=|z(y)|>=2 and |Z(h)|<=2. The two shell
    # integrals are <=0.1 log(3R/2); the central term <=-4 log(3R/4);
    # the center kernels contribute <=2s log(3R^2/2). Since
    # 0.1-4+4s<=0, the whole expression is <=
    # S+(0.1+2C)log(3/2)+4log(4/3)-2*pi*y.
    tail_at_two = (-F(39,10)*SCALE + F(ln_bounds(10,1)[1],5)
                   + (F(1,10)+2*C)*ln_bounds(3,2)[1]
                   + 4*ln_bounds(4,3)[1] - F(4*314159,100000)*SCALE)
    if tail_at_two > -10*SCALE:
        raise ArithmeticError("Tail upper bound was not verified")
    upper = [-10*SCALE]*len(ROWS)
    for l in range(2*T):
        u = l+1
        base = base_upper(l,u)
        kernels = [kernel_upper(l,u,25*j) for j in range(sites)]
        for i,row in enumerate(ROWS):
            weighted = sum(w*k for w,k in zip(row,kernels))
            val = base + ceil(F(39*i*weighted, 40*20*10000))
            upper[i] = max(upper[i],val)
    # Round V upwards to multiples of 1/1000 for direct reuse.
    knots = [ceil(F(1000*v,SCALE)) for v in upper]
    integral = C*F(knots[0]+2*sum(knots[1:-1])+knots[-1], 2*20*1000)
    rate = integral-2*C*C*F(ln_bounds(39,20)[0],SCALE)+3*C*C
    print("V(s_i) numerators at denominator 1000:",knots)
    print("Exact integral of V:",integral)
    print("Rational contour-rate upper bound:",rate)
    print("Upper bound rounded towards +infinity at denominator 1000000:",
          ceil(rate*1000000))
    if rate >= F(-39,10):
        raise ArithmeticError("Target contour rate -39/10 was not verified")
    print("PASS: A_up < -39/10")


if __name__ == "__main__":
    main()
