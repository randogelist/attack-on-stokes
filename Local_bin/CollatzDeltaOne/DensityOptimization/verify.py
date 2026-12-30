"""Arithmetic checks for the two density arguments. Stock Python 3, no dependencies.
The modular orbit check is separate (returns.cpp). No Lean code runs here.
"""
from fractions import Fraction as F
from math import factorial
from decimal import Decimal, localcontext


def need(test, what):
    if not test:
        raise ArithmeticError(what)


def external():
    # Keep the full exponent from Summit.uniform through the discarded-set recursion.
    p, e = 65536, 1602896
    b = F("0.727868")
    need(b.numerator**p * 2**(e - 24*p) > b.denominator**p, "opening rate")
    f = b / 2**24
    for q in ["1.350728", "1.557629", "1.998978", "2.713993", "3.625490"]:
        f = F(q) * f**2
    need(f*2**762 < F("1.09174"), "five stages")
    s = (F(".000342") - F(".190476")*F(2,3)*f*2**753) * 2**16 / F("1.04")
    need(s > F("4.48868"), "source price")
    blocks = [(185,4),(179,6),(287,7),(630,7),(846,8),(965,9),(1671,9)]
    need(tuple(map(sum, zip(*blocks))) == (4763,50), "header")
    need(60*37+8*3470+4763==34743 and 13*37+50==531, "suffix")
    # d <= 347 + m log_2(3), with m at most the number of marks of the
    # next fixed block of length >= d. The resulting bit limits are exact.
    m = 6881
    for length, marks in [(34743,531), (1671,9), (630,7)]:
        cap = 347 + (3**m).bit_length() - 1
        print("gap <=",cap,"fits block",length,"so marks <=",marks)
        need(cap <= length, "block containment")
        m = marks
    need(347+(3**m).bit_length()-1 == 358, "search limit")
    need(771+19797+34743+120-841==54590, "exponent accounting")
    z = s * F(3**531, 2**841)
    need(z > F(55,8), "source + suffix")
    need(F(6,5)*z > 8, "all N count")
    # t >= 2^80427, x >= (2/5)(1-1/t)N. A rational upper bound for
    # log(1/alpha) follows from a lower Taylor bound on exp.
    alpha, ell = F("0.399999"), F("0.9163")
    need(F(2,5)*(1-F(1,2**80427)) > alpha, "interval")
    need(sum(ell**k / factorial(k) for k in range(12)) > 1/alpha, "log")
    need(6*z > 45*ell, "harmonic bound")
    need(168*3*z > 108*32 and 108>102, "two-interval bound")
    print("scaled source mass >",format(float(s),".10f"),"(display rounded)")
    print("coefficient of 2^-54590 from harmonic estimate:",format(float(6*z/ell),".9f"))
    with localcontext() as ctx:
        ctx.prec = 15
        print("45 * 2^-54590 =",Decimal(45) / Decimal(2)**54590)
        print("3 * 2^-54604 =",Decimal(3) / Decimal(2)**54604)


def geom(k,q):
    return 2**k * factorial(k) / (q * (1-q)**k)


def internal():
    # Conditional on the original analytic lemmas in the local Trimmed proof.
    a,b = F("3.141592")/28, F("3.141593")/28
    theta = F(".987465")
    need(a-b**3/6 > F(".111964") and 1-F(".111964")**2 <= theta, "sin bound")
    k,M,eps = 12,2850,F(1,2**75)
    K = 2*M+1
    d = 100*(K+1)
    need(20**k * (theta**M + 2*(K+1)*eps) <= 1-F(1,2048), "contraction")
    def enough(u):
        return d*(13*(u+1)+1)**(2*K)*2**150 <= 2**u
    lo,hi=4*K,300000
    need(not enough(lo) and enough(hi), "initial bracket")
    while hi-lo>1:
        mid=(lo+hi)//2
        if enough(mid):
            hi=mid
        else:
            lo=mid
    U=hi
    need(enough(U) and not enough(U-1) and U>=4*K, "Bernoulli cutoff")
    need(100*(U+1)<=2**U, "log constraint")
    # T_0 of EffectiveScale for the other cost term.
    h = d*F(3,2)*geom(2,F(121,128))/eps
    T0 = -(-h.numerator//h.denominator)
    need((T0+1)*d < 2**U and 1000<2**U, "first cost term")
    # C = 2^(kU) is large enough for i < 2^U and for 2048 outsideCost.
    C = 2**(k*U)
    need(2048*20*geom(k,F(999,1000)) <= C, "atypical")
    A = 128**k * (4*geom(k,F(3,4)) + 3*(3**128+1)*C)
    B = geom(9,F(99,100))
    # For t>=50000 and d'=floor(t/100), (t+1) <= 101 d'.
    need(100*501<=101*500, "scale")
    L = (3**40+1)*101**9 * (A+B)
    # Loss <= L/(t+1)^7. Bound using the existing square-loss interface.
    a = (4*L.numerator//L.denominator).bit_length()
    exponent=(a+5)//6
    need(2**(6*(exponent-1)) < 4*L <= 2**(6*exponent), "depth")
    print("internal cutoff exponent U =",U)
    print("internal depth exponent =",exponent)
    print("PASS: arithmetic only, separate from the modular check and Lean.")


if __name__=="__main__":
    external()
    internal()
