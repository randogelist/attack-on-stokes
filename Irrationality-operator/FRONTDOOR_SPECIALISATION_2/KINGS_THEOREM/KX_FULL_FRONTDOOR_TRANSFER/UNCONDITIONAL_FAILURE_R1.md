# KX07 unconditional integration: request-bound failure and KX03 handoff

Classification: NATIVE_WORK_FAIL_AT_PIN. Not a closure receipt.

- Request: kings-kx07-unconditional-55437da4-e02-r1
- Scheduler publication: e8fbe22034e4cbeef1c3c22d2afc0234ce6b2789
- Source: 55437da45185b9a4b77c00f03642cb18a1e758f6
- Package: Irrationality-operator
- Worker: leaner-e-02 (Leaner-02, slot 02)
- Run: 48179216375, attempt 1
- Target: +FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.UNCONDITIONAL_SUB_PACKAGE_MAIN:leanArts
- State: FINISHED; phase: build; exit: 1
- Finished UTC: 2026-12-08T22:45:51.230066+00:00
- Evidence: operator-supplied request-bound native diagnostics, exact binding matched.

The repeated out-of-date probes are followed by actual Lean elaboration at
3803/3807. The failing module is
KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_04.PolynomialQuadraticProvider.
The final KX07 receiver is not established by this failed attempt.

## Scoped repair handoff

At inspected main 43e888b4a1baf0408aa40d3207ae00287affa83d the failing file
has the same Git blob identity as the requested revision. KX03 owns the
provider; no sibling source is changed by this record.

1. In kx03_gradient_mul_X (line 71 positive branch), append
   `<;> ring` to the existing simp invocation, or explicitly close the
   residual additive commutation with `exact add_comm _ _`.
2. In kx03_polynomial_quadratic_bound (line 127), replace the ambiguous
   induction invocation with the explicit motive:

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

The existing three branch bodies can be retained as a candidate.
The exact vendored signature was read from
LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Algebra/MvPolynomial/Basic.lean,
lines 386–390, at inspected main. The implicit parameter is named
motive, and the explicit order is p, C, add, mul_X. This verifies the
source-level API shape only, not tactic elaboration or branch correctness.

## Release gate

Repair and work-check the KX03 native endpoint on its assigned worker.
After matching successful provider evidence, rebind the unchanged KX07
unconditional receiver to a fresh exact source revision and authorized
native request. Preserve the failed request, all prior local and
conditional receipts, and the frozen KINGS target. No new request,
polling, local Lean/Lake/kernel execution, cache modification, or
evidence promotion is authorized by this handoff.
