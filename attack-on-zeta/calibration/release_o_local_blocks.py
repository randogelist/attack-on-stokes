#!/usr/bin/env python3
"""Certify upper bounds on the zero multiplicities of 30 rational local pencils.

Polynomial coefficients below are in ascending order. Nonzero reduction of a
specified coefficient modulo 1009 proves that the rational coefficient is
nonzero. All input denominators have prime factors below 1009. Standard
library only. A successful run prints the certificate coefficient for each
class shape, with the three columns ordered by increasing class size.
"""

from math import comb, prod

PRIME = 1009


def inverse(value):
    return pow(value % PRIME, -1, PRIME)


def times_linear(polynomial, root):
    result = [0] + polynomial[:]
    for i, value in enumerate(polynomial):
        result[i] = (result[i] - root * value) % PRIME
    return result


def quotient(polynomial, root):
    """Polynomial quotient on division by v-root, even for a repeated index."""
    result = [0] * (len(polynomial) - 1)
    carry = 0
    for i in range(len(polynomial) - 1, 0, -1):
        carry = (polynomial[i] + root * carry) % PRIME
        result[i - 1] = carry
    return result


def determinant(matrix):
    rows = [row[:] for row in matrix]
    value = 1
    for col in range(len(rows)):
        pivot_row = next((r for r in range(col, len(rows)) if rows[r][col]), None)
        if pivot_row is None:
            return 0
        if pivot_row != col:
            rows[col], rows[pivot_row] = rows[pivot_row], rows[col]
            value = -value
        pivot = rows[col][col]
        value = value * pivot % PRIME
        reciprocal = inverse(pivot)
        for row in range(col + 1, len(rows)):
            multiplier = rows[row][col] * reciprocal % PRIME
            for j in range(col + 1, len(rows)):
                rows[row][j] = (rows[row][j] - multiplier * rows[col][j]) % PRIME
    return value


def pencil_coefficient(matrix, degree):
    """Recover one coefficient of det(Y I + matrix) by Newton interpolation."""
    size = len(matrix)
    values = []
    for y in range(size + 1):
        rows = [r[:] for r in matrix]
        for j in range(size):
            rows[j][j] = (rows[j][j] + y) % PRIME
        values.append(determinant(rows))
    answer = 0
    basis = [1]
    for j in range(size + 1):
        if degree < len(basis):
            answer = (answer + values[0] * basis[degree]) % PRIME
        values = [(b - a) % PRIME for a, b in zip(values, values[1:])]
        basis = [c * inverse(j + 1) % PRIME for c in times_linear(basis, j)]
    return answer


def local_matrix(grid):
    size = len(grid)
    polynomial = [1]
    for node in grid:
        polynomial = times_linear(polynomial, node)
    bernoulli = [1]  # Bernoulli B_1 = -1/2.
    for n in range(1, size + 1):
        total = sum(comb(n + 1, j) * b for j, b in enumerate(bernoulli))
        bernoulli.append(-total * inverse(n + 1) % PRIME)
    functional = [0 if n < 5 else
                  prod(range(n - 4, n + 1)) * bernoulli[n - 5] * inverse(720) % PRIME
                  for n in range(size + 1)]
    harmonic = [0]
    for j in range(1, size + 1):
        harmonic.append((harmonic[-1] + inverse(j ** 7)) % PRIME)
    denominators = [inverse(prod(j - k for k in grid if k != j)) for j in grid]
    matrix = []
    for r in grid:
        row = []
        first = quotient(polynomial, r)
        for j, s in enumerate(grid):
            second = quotient(first, s)
            moment = sum(a * b for a, b in zip(second, functional))
            diagonal = harmonic[r if r >= 0 else -r - 1] if r == s else 0
            row.append((-diagonal - moment * denominators[j]) % PRIME)
        matrix.append(row)
    return matrix


def main():
    if any(PRIME % j == 0 for j in range(2, 32)):
        raise ArithmeticError("Coefficient modulus is not prime")
    print("q   coefficient at degrees (given after slash), smallest to largest class")
    for q in range(1, 11):
        degrees = [2, 2, 2] if q < 3 else ([2, 1, 0] if q == 3 else [0, 0, 0])
        grids = (range(-q, q), range(-q, q + 1), range(-q - 1, q + 1))
        certificates = [pencil_coefficient(local_matrix(list(grid)), degree)
                        for grid, degree in zip(grids, degrees)]
        if any(c == 0 for c in certificates):
            raise ArithmeticError(f"Zero certificate at q={q}")
        print(f"{q:2d}  " + "   ".join(f"{c}/{d}" for c, d in zip(certificates, degrees)))


if __name__ == "__main__":
    main()
