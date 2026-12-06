"""Reproduce or audit finite exact zeta-three determinant witnesses.

Standard library only.  The reviewed symmetric Bareiss engine computes
the actual roots from the reciprocal-cube difference Gram matrix.  A
separate audit recomputes every interval decision using Fraction and a
floor operation, and checks the integer residues and margins as well.

Default usage, from any working directory:
    python path/to/calibration/tools/zeta3_determinant_probe.py

Optional positional arguments are maximum order and output JSON path.
Use --from-raw PATH to audit an existing full raw probe without repeating
the Gram computation.  No numerical zeta value or known irrationality
result is used.  This is exact Python evidence, not a Lean certificate.
"""

import argparse
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def shifted_record(k, n, U, V):
    """Integer version of the full shifted certificate, without a budget."""
    F = math.factorial(k)
    S = (n + 1) ** 2 * (n + 2) ** 2
    T = n ** 2 * (n + 1) ** 2
    R = (F * (U * S + V)) % (V * S)
    margin = S * T * V - T * R - F * V * (S - T)
    return {
        "k": k, "n": n, "F": F, "S": S, "T": T,
        "U": str(U), "V": str(V), "R": str(R),
        "integer_margin": str(margin),
    }


def compute_raw(max_order, max_k):
    """The original exact symmetric Bareiss computation, retaining roots in memory."""
    N = max_order
    L = math.lcm(*range(1, 2 * N + 1))
    scale = L ** 3
    v = [(L // k) ** 3 for k in range(1, 2 * N + 1)]
    A = [[v[i + j] - v[i + j + 1] for j in range(N)] + [v[i]]
         for i in range(N)]
    A.append([v[j] for j in range(N)] + [0])
    previous = 1
    roots = []
    first = {}
    start = time.monotonic()
    factorials = {k: math.factorial(k) for k in range(1, max_k + 1)}

    for k in range(N):
        pivot = A[k][k]
        assert pivot > 0
        for i in range(k + 1, N + 1):
            for j in range(i, N + 1):
                numerator = pivot * A[i][j] - A[i][k] * A[k][j]
                q, rem = divmod(numerator, previous)
                assert rem == 0, (k, i, j)
                A[i][j] = q
                A[j][i] = q
        n = k + 1
        r = Fraction(-A[N][N], scale * pivot)
        assert r > 0
        U, V = r.numerator, r.denominator
        S = (n + 1) ** 2 * (n + 2) ** 2
        T = n ** 2 * (n + 1) ** 2
        passing = []
        for f_index, F in factorials.items():
            if F * (S - T) > S * T:
                continue
            w = shifted_record(f_index, n, U, V)
            if int(w["integer_margin"]) >= 0:
                passing.append(f_index)
                if f_index not in first:
                    first[f_index] = {
                        "k": f_index, "n": n, "F": F, "S": S, "T": T,
                        "numerator": str(U), "denominator": str(V),
                        "shifted_remainder": w["R"],
                        "integer_margin": w["integer_margin"],
                    }
                    print(json.dumps({"first_witness": f_index, "n": n,
                                      "denominator_digits": len(str(V))}), flush=True)
        roots.append({"n": n, "numerator": str(U), "denominator": str(V),
                      "denominator_digits": len(str(V)), "passing_k": passing})
        previous = pivot
        if n % 10 == 0 or n == N:
            print(json.dumps({"computed_order": n,
                              "elapsed_seconds": round(time.monotonic() - start, 3)}), flush=True)
    return {"max_order": N, "roots": roots,
            "first_witnesses": [first[k] for k in sorted(first)]}


def validate_and_compact(raw, max_k):
    """Recompute decisions independently of stored pass flags and stored margins."""
    N = raw["max_order"]
    assert len(raw["roots"]) == N and N >= 1 and max_k >= 1
    first = {}
    metadata = []
    previous_root = None
    width_limits = []

    for expected_n, row in enumerate(raw["roots"], start=1):
        n = row["n"]
        assert n == expected_n
        U, V = int(row["numerator"]), int(row["denominator"])
        assert U > 0 and V > 0 and math.gcd(U, V) == 1
        assert row["denominator_digits"] == len(str(V))
        r = Fraction(U, V)
        if previous_root is not None:
            assert previous_root < r
        previous_root = r
        if n == 1:
            assert r == Fraction(8, 7)
        if n == 2:
            assert r == Fraction(4887, 4105)
        S = (n + 1) ** 2 * (n + 2) ** 2
        T = n ** 2 * (n + 1) ** 2
        assert 0 < T < S
        width_limits.append(Fraction(S * T, S - T))
        passing = []
        for k in range(1, max_k + 1):
            F = math.factorial(k)
            # Independent exact interval-cell test, with no width pruning.
            lower = F * (r + Fraction(1, S))
            width = F * (Fraction(1, T) - Fraction(1, S))
            frac_lower = lower - lower.numerator // lower.denominator
            rational_pass = frac_lower + width <= 1
            w = shifted_record(k, n, U, V)
            R, margin = int(w["R"]), int(w["integer_margin"])
            assert 0 <= R < V * S
            assert frac_lower == Fraction(R, V * S)
            assert margin == S * T * V - T * R - F * V * (S - T)
            assert rational_pass == (margin >= 0)
            if rational_pass:
                passing.append(k)
                if k not in first:
                    w["first_passing_n_in_search"] = n
                    w["denominator_digits"] = len(str(V))
                    first[k] = w
        assert passing == row["passing_k"]
        metadata.append({"n": n, "denominator_digits": len(str(V)), "passing_k": passing})

    archived = {w["k"]: w for w in raw["first_witnesses"]}
    assert len(archived) == len(raw["first_witnesses"])
    assert set(archived) == set(first)
    for k, w in first.items():
        old = archived[k]
        for key in ("k", "n", "F", "S", "T"):
            assert old[key] == w[key]
        for old_key, new_key in (("numerator", "U"), ("denominator", "V"),
                                 ("shifted_remainder", "R"), ("integer_margin", "integer_margin")):
            assert int(old[old_key]) == int(w[new_key])
        assert int(w["integer_margin"]) >= 0

    max_width_multiplier = max(width_limits)
    width_cutoff_k = 1
    while math.factorial(width_cutoff_k) <= max_width_multiplier:
        width_cutoff_k += 1
    assert all(math.factorial(width_cutoff_k) > bound for bound in width_limits)

    return {
        "schema_version": 1,
        "evidence_classification": {
            "kind": "exact Python integer and rational arithmetic",
            "lean_certificate": False,
            "new_native_certificate": False,
            "cofinality_claimed": False,
            "used_numeric_zeta": False,
            "used_known_irrationality": False,
        },
        "root_definition": "determinantRoot 3 n = b_n^T G_n^(-1) b_n",
        "gram_entries": "G_n[i,j] = 1/(i+j+1)^3 - 1/(i+j+2)^3; b_n[i] = 1/(i+1)^3",
        "algorithm": "exact symmetric fraction-free Bareiss elimination, followed by reduced Fraction",
        "generator": "tools/zeta3_determinant_probe.py",
        "integer_encoding": "U, V, R, integer_margin are exact base-10 strings; other fields are JSON integers",
        "certificate": {
            "F": "k!", "S": "(n+1)^2*(n+2)^2", "T": "n^2*(n+1)^2",
            "R": "(F*(U*S+V)) mod (V*S)",
            "integer_margin": "S*T*V - T*R - F*V*(S-T)",
            "passes_iff": "integer_margin >= 0 (positivity guards hold for these records)",
        },
        "search_bounds": {"min_n": 1, "max_n": N, "min_k": 1, "max_k_explicitly_checked": max_k},
        "validation": {
            "root_records_checked": N,
            "certificate_pairs_checked": N * max_k,
            "reduced_fraction_gcds_checked": True,
            "consecutive_order_indexing_checked": True,
            "strict_root_monotonicity_checked": True,
            "first_two_roots_checked": True,
            "residues_and_integer_margins_recomputed": True,
            "fraction_and_floor_interval_test_agrees": True,
            "stored_first_passing_orders_recomputed": True,
            "all_stored_per_order_pass_sets_recomputed": True,
        },
        "prior_independent_normalized_system_checks": {
            "date": "2026-12-06",
            "classification": "previously observed exact Python evidence, preserved without rerunning",
            "performed_by_this_stdlib_script": False,
            "method": "independent exact SymPy solution of reciprocal-cube annihilation rows plus coefficient-sum-one row",
            "orders": [n for n in (5, 7, 17, 36) if n <= N],
            "all_annihilation_rows_checked": True,
            "normalization_checked": True,
            "harmonic_readout_equal_to_bareiss_root": True,
            "lean_or_native_certificate": False,
        },
        "bounded_observations": {
            "no_witness_k": [k for k in (11, 12) if k <= max_k and k not in first],
            "no_witness_scope": "all orders from min_n through max_n only",
            "necessary_width_rejection": {
                "all_k_at_least": width_cutoff_k,
                "scope": "all searched orders; extension to larger k uses monotonicity of factorial",
                "necessary_condition": "k!*(S-T) <= S*T",
                "max_admissible_multiplier_numerator": str(max_width_multiplier.numerator),
                "max_admissible_multiplier_denominator": str(max_width_multiplier.denominator),
                "factorial_at_first_rejected_k": str(math.factorial(width_cutoff_k)),
            },
            "unbounded_or_cofinal_conclusion": False,
        },
        "first_witnesses": [first[k] for k in sorted(first)],
        "per_order_metadata": metadata,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("max_order", nargs="?", type=int, default=80)
    parser.add_argument("output", nargs="?", type=Path,
                        default=Path(__file__).resolve().parents[1] / "ZETA3_ARITHMETIC_WITNESSES.json")
    parser.add_argument("--max-factorial-index", type=int, default=30)
    parser.add_argument("--from-raw", type=Path,
                        help="audit an existing full raw probe instead of recomputing roots")
    args = parser.parse_args()
    if args.max_order < 1 or args.max_factorial_index < 1:
        parser.error("maximum order and maximum factorial index must both be positive")
    if args.from_raw:
        raw = json.loads(args.from_raw.read_text())
        assert raw["max_order"] == args.max_order
    else:
        raw = compute_raw(args.max_order, args.max_factorial_index)
    report = validate_and_compact(raw, args.max_factorial_index)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"saved": str(args.output), "validation": report["validation"],
                      "first_witnesses": {w["k"]: w["n"] for w in report["first_witnesses"]}}), flush=True)


if __name__ == "__main__":
    main()
