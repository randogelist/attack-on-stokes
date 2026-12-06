"""Exact rational integration of candidate zeta(7) collision-class bounds.

This verifies the finite profile arithmetic only.  The determinant valuation
inequality and its limiting use require the accompanying mathematical proof.
No Lean, numerical zeta evaluation, hashing, or CI access is performed.
"""

from fractions import Fraction as F
from itertools import combinations
import json

BETA = F(3, 40)


def at(line, x):
    return line[0] * x + line[1]


def costs(m, t, e):
    low = m - t
    k = m - 1
    row = low * (k + e) + t * max(k + e, 7)
    pair = max(low - 1, 0)
    whole = m - 1 if k + e > 7 else pair
    cb = e * m + max(s * (m - e - s) + 7 * min(s, t)
                     for s in range(m + 1))
    return row - pair, row - whole, cb


def profile_integrals(a, b):
    extent = int(1 / a) + 4
    shifts = range(-extent, extent + 1)
    lines = {(F(0), F(0)), (F(1, 2), F(0))}
    for r in shifts:
        for endpoint in (BETA, F(1)):
            lines.add((-F(r), endpoint))
            lines.add((F(r), -endpoint))
        lines.add((F(1 - r), F(0)))
        lines.add((F(r - 1), F(0)))
    cuts = {a, b}
    if a < F(11, 24) < b:
        cuts.add(F(11, 24))
    for l, m in combinations(lines, 2):
        if l[0] != m[0]:
            x = (m[1] - l[1]) / (l[0] - m[0])
            if a < x < b:
                cuts.add(x)
    xs = sorted(cuts)
    totals = [F(0), F(0), F(0)]
    cells = 0
    for x0, x1 in zip(xs, xs[1:]):
        x = (x0 + x1) / 2
        e = int(x < F(11, 24))
        ordered = sorted(lines, key=lambda l: at(l, x))
        for lower, upper in zip(ordered, ordered[1:]):
            y = (at(lower, x) + at(upper, x)) / 2
            if not 0 < y < x / 2:
                continue
            nodes = [u for r in shifts for u in (y + r * x, -y + r * x)
                     if BETA < u < 1]
            if not nodes:
                continue
            m = len(nodes)
            t = sum(u > x for u in nodes)
            weights = costs(m, t, e)
            area = (x1 - x0) * (at(upper, x0) - at(lower, x0)
                                  + at(upper, x1) - at(lower, x1)) / 2
            assert area >= 0
            for i, weight in enumerate(weights):
                totals[i] += area * weight
            cells += 1
    return totals, cells


if __name__ == "__main__":
    bands = [(F(1, 2), F(1)), (F(1, 3), F(1, 2)),
             (F(1, 4), F(1, 3)), (F(1, 5), F(1, 4))]
    expected_old = [F(7929, 6400), F(51857, 57600),
                    F(143369, 268800), F(109981, 288000)]
    aggregate = [F(0), F(0), F(0)]
    output = []
    for (a, b), expected in zip(bands, expected_old):
        values, cells = profile_integrals(a, b)
        assert values[0] == expected, (a, b, values[0], expected)
        aggregate = [v + w for v, w in zip(aggregate, values)]
        output.append({"band": [str(a), str(b)], "reflected_pair": str(values[0]),
                       "whole_class": str(values[1]), "minor_bound": str(values[2]),
                       "minor_bound_decimal": float(values[2]), "cells": cells})
    lam = F(37, 40)
    s = F(3, 40)
    log_two_lower = 2 * (F(1, 3) + F(1, 81) + F(1, 1215))
    log_ratio_upper = -log_two_lower - s - s*s/2 - s*s*s/3
    energy_upper = (2 * lam * lam * log_ratio_upper - 3 * lam * lam
                    - lam / 100 + F(27, 40))
    assert energy_upper == -F(40067246863, 12441600000)
    assert energy_upper < -F(161, 50)
    log_two_upper = F(56, 81) + F(1, 540)
    remaining = F(161, 50) - aggregate[2]
    integer_margin = remaining - F(7, 15) * log_two_upper
    assert remaining == F(23333, 72000)
    assert integer_margin == F(1111, 1944000)
    c = F(12, 25)
    derivative_bound = F(35, 32) + c - c**3/3 + c**5/5 - F(31, 20)
    potential_bound = (F(21, 40) * (-F(112, 81) - F(559, 10000))
                       - F(144, 697) + F(19, 20))
    assert derivative_bound == -F(12528001, 1562500000)
    assert potential_bound == -F(89376241, 7527600000)
    assert potential_bound < -F(1, 100)
    print(json.dumps({"bands": output,
                      "totals": {key: str(value) for key, value in
                                 zip(("reflected_pair", "whole_class", "minor_bound"),
                                     aggregate)},
                      "saving_from_minor_bound": str(aggregate[0] - aggregate[2]),
                      "energy_upper": str(energy_upper),
                      "clean_energy_upper": "-161/50",
                      "remaining_small_prime_budget": str(remaining),
                      "integer_budget_log_margin": str(integer_margin),
                      "evidence": "Exact rational profile and constant arithmetic only; "
                                  "no Lean check and no proof of the small-prime condition."},
                     indent=2))
