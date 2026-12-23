# PreLean pass 7 — compact prime-error reuse and exact O02 boundary

## Reused endpoint

The repository already contains:

`RHNative.CompactPrimeError.eventually_primeError_le_rpow`

with exact type:

    ∀ P {ε}, 0 < ε / 6 ∧ ε < 1 / 100 →
      ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤
        x ^ (8 * ε + 2⁻¹ - 1)

`URHCXSpine.CX_ARITHMETIC_CI_RUN` is exactly this proposition.
`URHCXSpine.dirichlet_of_CX_1` then gives
`URHCXSpine.DirichletLZerosOnLine`.

`O02DirichletReuse.lean` packages this chain:

1. `compact_prime_error_supplies_CX1`;
2. `dirichlet_zeros_on_line_of_compact_prime_error`;
3. a compatibility wrapper accepting `CX_GIGA_GP` (the GIGA premise is
   intentionally unused because the compact prime-error theorem already
   proves the stronger input independently).

## Crucial source/evidence distinction

This is NOT a new GIGA deduction. It reuses the compact GRH prime-error
endpoint from the supplied compact proof source. Its proof route goes
through `Data.exists_family_covolumeSq_le`, `integral_forms_long`, and
`RHNative.CompactPrimeError.star_inequality`, followed by the polar
prime-error argument.

The GIGA E01 fixed-scalar endpoint is a different interface. Its
`NativeGIGACertificate` exposes fixed scalar, local norm, and denominator
table data, but no direct theorem in the inspected source identifies that
certificate with the compact `primeError` remainder for every P.

## Exact O02 consequence

The reciprocal spine gives all-character Dirichlet zero localization.
The Langlands identity atlas records the route:

    DirichletLZerosOnLine
      ↔ FiniteDirichletFactorizationGRH
      ↔ cyclotomic Dedekind RH
      ↔ abelian-over-Q Dedekind RH
      ↔ selected all-field Dedekind RH

Only the first equivalence is already in the closed identity-adapter
layer. The finite-factorization-to-cyclotomic and cyclotomic-to-abelian
Dedekind bridges are explicit B-Tier obligations. The abelian-to-all-field
Dedekind bridge is also explicitly open.

The six-link O02 receiver requires `GALOIS_DEDEKIND_RH` for every finite
Galois number field. The `Tower.occurs` field ranges over every number
field, not only abelian or cyclotomic extensions.

## Why this does not close O02

`Data.E` in the compact/GIGA construction is cyclotomic over a fixed
quadratic CM base. Even if its Dirichlet readout gives the abelian
Dedekind subfamily, it does not prove Dedekind RH for arbitrary
nonabelian Galois fields.

The exact missing bridge is:

    abelian-over-Q Dedekind RH → GALOIS_DEDEKIND_RH

or a direct field-level construction proving `FieldLevels T` for the
genuine cofinal tower. The current GIGA prime table does not supply that
transfer.

## Current source changes

- `urh-giga-prelean/lakefile.toml` now depends on `urh-cx-reciprocal`.
- `URHGIGAPreLean/O02DirichletReuse.lean` exposes the compact prime-error
  to Dirichlet zero-line chain.
- `URHGIGAPreLean/Main.lean` imports the new module.

These are PreLean source changes only. No package build was run.

## Status

- Compact prime-error → CX_1: existing source theorem reused.
- CX_1 → DirichletLZerosOnLine: existing reciprocal endpoint reused.
- Dirichlet → finite factorization identity: existing project identity.
- finite factorization → cyclotomic Dedekind RH: open B-Tier bridge.
- cyclotomic → abelian Dedekind RH: open B-Tier bridge.
- abelian → all-field / nonabelian Galois Dedekind RH: open B-Tier bridge.
- CX_GIGA_GP → arbitrary Galois FieldLevels: still WX/O02.
- O03-O06 shared automorphic construction: still WX.
- No CX-only URH theorem established.