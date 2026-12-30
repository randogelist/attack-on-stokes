"""Reproduce the integer parameter search for EnergyCert.lean.

Run with stock Python 3. This only checks arithmetic. Lean proves the
underlying inequalities and the result about the ordinary Collatz map.
"""
from fractions import Fraction as Q
from math import factorial

expected = [
    (1, 63, 16, 624, 624),
    (2, 118, 19, 1118, 1742),
    (3, 173, 21, 1609, 3351),
    (4, 227, 25, 2096, 5447),
    (5, 282, 27, 2588, 8035),
    (6, 337, 29, 3079, 11114),
    (7, 391, 34, 3568, 14682),
    (8, 446, 35, 4058, 18740),
    (9, 501, 37, 4549, 23289),
    (10, 556, 39, 5041, 28330),
    (11, 610, 43, 5528, 33858),
    (12, 665, 45, 6019, 39877),
]


def need(value):
    if not value:
        raise ArithmeticError("parameter comparison failed")


def search(k):
    # For any K the smallest feasible e minimizes the sufficient cutoff.
    # A monotone lower bound on that cutoff ends the search.
    best = None
    for K in range(1024):
        if best and 114 * (8*K + 20) + 880 > 103 * best[0]:
            break
        damping = Q(35, 27) * Q(67, 69)**(K+1)
        slack = Q(2047, 2048 * 5**k) - damping - Q(K+1, 2**60)
        if slack <= 0:
            continue
        for e in range(61):
            if Q(2*(K+1), 2**e) <= slack:
                U = max(400, (114*(8*K+20+2*e)+880+102)//103)
                candidate = (U, K, e)
                if best is None or candidate < best:
                    best = candidate
                break
    return best


def geom(k, q):
    return 2**k * factorial(k) / (q * (1-q)**k)


def main():
    row = Q(1)
    for m in range(1, 7):
        row *= (1 + Q(1, 16**m))**2
    need(row <= Q(8, 7))
    need(Q(8, 7)**57 <= 2**11)
    need(3**200 < 4**159)
    P = 0
    print("order  K  e  U  cumulative")
    for k, K, e, U, target in expected:
        need(search(k) == (U, K, e))
        need(5**k * ((K+1) * (Q(2, 2**e) + Q(1, 2**60)) +
                     Q(35,27) * Q(67,69)**(K+1)) <= Q(2047, 2048))
        need(2048 * 20 * geom(k, Q(199999, 200000)) <= 2**400)
        P += U
        need(P == target)
        print(k, K, e, U, P)
    C = 2 ** expected[10][-1]
    A = 128**11 * (4*geom(11,Q(3,4)) + 3*C) * (3**64+1)
    loss = (3**40+1) * 101**9 * (A + geom(9,Q(99,100)))
    need(2**(6*5693) < 4*loss <= 2**306 * C == 2**(6*5694))
    print("PASS. 5694 is the smallest integer depth exponent for this loss and the 4L test.")


if __name__ == "__main__":
    main()
