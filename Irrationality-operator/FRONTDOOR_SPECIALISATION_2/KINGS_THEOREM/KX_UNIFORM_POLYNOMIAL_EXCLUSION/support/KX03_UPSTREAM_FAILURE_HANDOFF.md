# KX05 upstream work failure — KX03 repair handoff

Exact failed source: `43e8efd7c9895800d6acafe8fd24f00a5410b2f9`.
Request: `kings-kx05-upstream-43e8efd7-e02-r1`, run `48178931420`, attempt `1`, worker `leaner-e-02`.
Native FINISHED/build exit 1. See `../UPSTREAM_WORK_FAIL_43e8efd7.json`.

Both reported Lean errors are in KX03's `supplication_04/PolynomialQuadraticProvider.lean`.
Preserve the theorem statements. KX05's standalone conditional work pass is unaffected.

## Proposed repair 1: close the positive gradient-product branch

In `kx03_gradient_mul_X`, preserve the existing positive-branch simplification and append `<;> ring` to the `simp` tactic, or close the residual goal explicitly with `exact add_comm _ _`. `Mathlib.Tactic.Ring` is already imported.

## Proposed repair 2: specify the polynomial induction motive

The exact vendored Mathlib source at `34e999e0b1c9895b0e9230c2cb2775f2d745145f`, `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Algebra/MvPolynomial/Basic.lean:386`, defines `MvPolynomial.induction_on` with implicit `motive` and three branches C/add/mul_X.
Replace the existing `refine MvPolynomial.induction_on P ?_ ?_ ?_` with:

```lean
  refine MvPolynomial.induction_on
    (motive := fun Q : ComplexPolynomial =>
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        ∀ (j : ℕ) (d : FullCode b), firstDifference j c d →
          digitScale j c d ≤ 1 →
          ‖kx03_polyDelta Q c d‖ ≤ A * digitScale j c d ∧
          ‖kx03_polyRemainder Q c d‖ ≤ B * (digitScale j c d)^2)
    P ?_ ?_ ?_
```

Retain the existing three branches. These are source-level repair suggestions, not Lean-verified corrections; further diagnostics may appear after elaboration reaches those branches.

## Ownership and retry

Do not duplicate the KX03 worker's repair or modify its sibling source from KX05. After a published corrected KX03 source is available, check the exact new source and use a fresh immutable request only when authorized. Preserve the failed request, all prior passes and caches. No compilation or polling is initiated by this record.
