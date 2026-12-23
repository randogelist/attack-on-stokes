"""Exact finite checks of the identities in the BA-089 bridge note.
This script checks the finite algebra. The analytic proofs are in BA089.Main.
"""
from fractions import Fraction as Q


def check():
    if not __debug__:
        raise RuntimeError('Run without -O so the arithmetic assertions execute.')
    count, terms = 0, 0
    for e, o in [(1, 0), (1, 1), (2, 2), (5, 5), (48, 48)]:
        def parity(j):
            return o if j % 2 else e

        # Independent constants stress the correction signs.
        J, W, u = Q(32, 7), Q(19, 13), Q(7, 11)
        k = 1 - e
        b = u + J/2 - Q(5, 2) - o
        B = (J + W)/2 - 3 + e
        N = 97
        weights = sum(Q(parity(j), j*(j-1)) for j in range(2, N + 1))
        assert 0 <= weights <= e + o
        for r in range(48):
            s = 2*r+2
            H = (J/2 + Q(1, s) + Q(1, s-1) - Q(3, 2)
                 + sum(Q(parity(j), j) for j in range(2, s)))
            if r == 0:
                assert H == J / 2
            else:
                assert H - previous == (Q(e, s-2) + Q(o, s-1)
                                        - Q(2, s*(s-2)) - Q(2, (s-1)*(s-3)))
            previous = H
            tail = Q(0)
            for j in range(2, N+1):
                moment = (Q(1, s+1)-Q(1, s+j)) / (j*(j-1))
                assert s*(s+1)*moment == Q(1, j)-Q(1, j+s)
                tail += parity(j)*moment
                terms += 1
            rest = sum(Q(parity(j), j) for j in range(N+1, N+s+1))
            assert s*(s+1)*tail + rest == sum(Q(parity(j), j) for j in range(2, s+2))
            if s >= 4:
                moment_E = (Q(1, 2*(s-1)) + (b-k)/s + Q(k,s*s)
                            + (o-B)/(s+1) + Q(o,(s+1)**2)
                            + tail + rest/(s*(s+1)))
                assert s*(s+1)*moment_E == H + (s+1)*u - s*W/2
                count += 1
    print(f'{count} complete correction identities, {terms} term identities and 5 parity cases passed.')


if __name__ == '__main__':
    check()
