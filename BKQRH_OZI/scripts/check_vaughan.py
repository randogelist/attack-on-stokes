"""Finite regression checks for the three terms of Vaughan's identity.

All logarithms of integers are compared by multiplying their arguments.
Every difference of logs is represented as the log of a positive rational.
This checks coefficients before applying the common twist and normalization.
It does not check polynomial cancellation or any infinite limit.
"""

from math import prod

LIMIT = 200
U_VALUES = (0, 1, 2, 3, 4, 5, 7, 10, 14, 25, 50, 100, 200, 201)
V_VALUES = (0, 1, 2, 4, 5, 9, 10, 20, 60, 150, 200, 201)


def arithmetic_tables():
    divisors = [[] for _ in range(LIMIT + 1)]
    for d in range(1, LIMIT + 1):
        for n in range(d, LIMIT + 1, d):
            divisors[n].append(d)
    mu = [0] * (LIMIT + 1)
    exp_lambda = [1] * (LIMIT + 1)
    for n in range(1, LIMIT + 1):
        primes = [p for p in divisors[n] if len(divisors[p]) == 2]
        if all(n % (p * p) for p in primes):
            mu[n] = (-1) ** len(primes)
        if len(primes) == 1:
            exp_lambda[n] = primes[0]
        assert prod(exp_lambda[d] for d in divisors[n]) == n
    return divisors, mu, exp_lambda


def check(u, v, divisors, mu, exp_lambda):
    convolution = [(1, 1)]
    tail = [0]
    for m in range(1, LIMIT + 1):
        a = b = 1
        for d in divisors[m]:
            if d <= u and m // d <= v:
                if mu[d] == 1:
                    a *= exp_lambda[m // d]
                elif mu[d] == -1:
                    b *= exp_lambda[m // d]
        assert a <= b * m and b <= a * m
        assert m <= u * v or a == b == 1
        convolution.append((a, b))
        tail.append(sum(mu[d] for d in divisors[m] if d > u))
        assert abs(tail[m]) <= len(divisors[m])
        assert m > u or tail[m] == 0

    for n in range(1, LIMIT + 1):
        # The short contribution is exactly Lambda(n) for n <= v.
        a = exp_lambda[n] if n <= v else 1
        b = 1
        for m in divisors[n]:
            t = n // m
            if m <= u:
                a *= t ** max(0, mu[m])
                b *= t ** max(0, -mu[m])
            if m <= u * v:
                a *= convolution[m][1]
                b *= convolution[m][0]
            if m > u and t > v:
                a *= exp_lambda[t] ** max(0, tail[m])
                b *= exp_lambda[t] ** max(0, -tail[m])
        assert a == exp_lambda[n] * b, (u, v, n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    tables = arithmetic_tables()
    for u in U_VALUES:
        for v in V_VALUES:
            check(u, v, *tables)
    print(f"{LIMIT * len(U_VALUES) * len(V_VALUES)} coefficient checks passed")
