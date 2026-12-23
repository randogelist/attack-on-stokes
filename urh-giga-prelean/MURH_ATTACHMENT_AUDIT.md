# M_URH attachment PreLean — CX_GIGA_GP → selectedUniversal

Branch: main
Mode: PreLean
Target: UNIVERSAL_RH selectedUniversal under CX_GIGA_GP only

## Recovered frozen receiver

The exact receiver source is
`OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/M_URH_EQUIVALENCE/main.lean`.

Its provider is exactly:

```lean
abbrev Provider := ℕ → ℕ → ℤ
```

Its definitions are:
- `denominator L m = 2^(Nat.clog 2 m + L)`;
- `signedPrefix h L j r = -(Σ_{m∈[2,r]} h j m / denominator L m) / 200`;
- `digit = floor signedPrefix`;
- `cubicSum = Σ_{r<k²} digit`;
- `Pass h L j k := cubicSum h L j k ≤ k³`;
- `AllPass h L := ∀ j k, 1≤j → 2≤k → Pass h L j k`.

Already-proved receiver endpoints:
- `spec_nonhalt_iff`: SpecNonhalt iff AllPass;
- `all_pass_iff_rows`: AllPass iff the row predicate under RowCalibration;
- `rows_iff_target`: row predicate iff target under two-way Coverage;
- `spec_nonhalt_iff_target`: complete conditional composition;
- `URH_OF_FINITE_EXISTENCE`: finite negative-score backend, but its soundness
  and witness existence are inputs, not GIGA consequences.

## New direct receiver lemma

`URHGIGAPreLean/MURHDirectReceiver.lean` defines
`IntegratedPotential` as 200 times the sum of the actual frozen
`signedPrefix` values.

It proves:
- `cubicSum_le_signedPrefix`;
- `pass_of_integratedCubicBound`;
- `allPass_of_integratedCubicBound`;
- `specNonhalt_of_integratedCubicBound`;
- `target_of_integratedCubicBound`, composing the bound with the existing
  `RowCalibration` and two-way `Coverage` receiver.

This is the Lean form of the paper reduction BX109:
if the actual frozen provider satisfies
`T_j(k²) ≤ 200*k³` for every j,k, then AllPass and SpecNonhalt follow.
This receiver lemma does not prove that integrated bound.

## Exact GIGA source interface

The relevant GIGA RH receiver is
`GPArithmetic.fit_deficiency_bound` in
`rh-red/RHRed/GIGAGP/main.lean`.

Its hypotheses explicitly include:
- actual `IsFitFamily θ`;
- finite `RamifiedUse` data `t,u`;
- finite lift set `A` and nonnegative projection parameter `d`;
- nonempty conjugate family `s`, embeddings `σ`, and exact norm relation;
- reduced denominator `b`, prime-supported `κ`, coprime numerator;
- nonzero auxiliary polynomial `P`;
- conjugate-uniform archimedean bound;
- deficient-prime and complementary finite-place bounds for P;
- deficient-prime row comparison for the same `W` and
  `inverseProduct θ t u i`.

Its conclusion is the exact residual budget:
`log residual / card(s) ≤ inverseCost + R/2 + correctionSum + d*(card A)*B₀`.

The E01 fixed-scalar CX endpoint supplies a different package:
`NativeGIGACertificate D Wstar`, including algebraicity, conjugate bounds,
local bounds, and a rounded prime table. It does not by itself construct the
specific `IsFitFamily`, `P`, `Y=inverseProduct`, or deficient-prime row
comparison required by `fit_deficiency_bound`.

## Important fixed-scalar gate

`NativeGIGACertificate D W` contains `IsAlgebraic ℚ W`.
Therefore CX_GIGA_GP as currently formalized implies
`IsAlgebraic ℚ (Wstar Q D)` for every Q,D. This is exposed as
`cx_giga_gp_algebraic` in `GIGAZeroDefect.lean`.

The analytical instantiation `Wstar = A0 * Zplus` must satisfy this
algebraicity requirement. It must be proved from the actual construction;
it cannot be inferred merely from the names of the factors.

## Exact residual endpoint and its limitation

The same native certificate contains `GIGA_GP b κ`, so
`GIGA_GP_iff_residual_eq_one` gives `residual b κ = 1` for that same
prescribed scalar Wstar. This is an exact fixed-scalar consequence.

It does NOT permit substituting the separate M_URH encoding scalar
`W_scalar = 2^(-Z)`. The source-reconciliation notes identify the actual
GIGA scalar as `W_GP = A0 * Zplus`, with its own comparison factors,
ramified-use data and inverseProduct Y. The M_URH singleton encoding is a
different scalar. The missing identity or controlled quotient is precisely
the BX111 coupling obstruction.

## Frozen B-Tier reductions reused

The project register `GIGA_GP_URH_B-TIER.txt` already contains:
- BX107: exact dyadic signed-aggregate encoding;
- BX108: singleton local-hypothesis audit;
- BX109: integrated potential bound → AllPass;
- BX110: nonpositive/positive sign split;
- BX111: singleton encoding / native GIGA scalar mismatch.

These are reused as paper reductions, not upgraded to Lean-verified
statements by this PreLean package.

## Remaining WX obligations

WX01 — actual provider / GIGA fit realization and uniform budget:
- recover exact frozen provider h_j(m) and its normalization;
- couple the signed aggregate to the actual W_GP without replacement;
- construct the actual fit family, P, inverseProduct Y and row comparison;
- prove every local and archimedean hypothesis;
- obtain uniform `T_j(k²) ≤ 200*k³`.

WX02 — RowCalibration for the actual selectedUniversal family.

WX03 — two-way Coverage between actual selectedUniversal obstructions and
the calibrated row family.

The receiver composition is already available once WX01-WX03 are supplied.
No current endpoint proves WX01-WX03 from CX_GIGA_GP.

## Formal status

- PreLean source: prepared.
- Existing GIGA r5 endpoint: native build pass.
- New M_URH receiver module: not yet compiled.
- Fixed-scalar algebraicity compatibility: exposed; analytic proof pending.
- GIGA-to-provider coupling: WX01 open.
- RowCalibration: WX02 open.
- Coverage: WX03 open.
- CX-only URH theorem: not established.

No extra CX input is intended. No RH/GRH assumption is permitted. No
conditional-formal-closure or mathematical closure is claimed.
