import PrimeHarness.SeriesEndpoint

/-!
Frozen endpoint, 2026-12-22.

The reference declaration is PrimeHarness.SeriesHarness.single_prime.
The series, evaluation point and certified verifier are fixed before the
prime is chosen. The verifier carries both accuracy and soundness.
The existential quantifier is confined to the premise.
-/

set_option autoImplicit false

open PrimeHarness.SeriesHarness

/-- The frozen name reuses the original proof with the same statement. -/
theorem TRANSCENDENCE_THEOREM
    (F : PowerSeries ℚ)
    (t : ℚ)
    (V : Certified F t) :
    (∃ p : ℕ, Nat.Prime p ∧ V.HaltsTrue p) →
      Transcendental ℚ (valueAt F t) :=
  PrimeHarness.SeriesHarness.single_prime F t V
