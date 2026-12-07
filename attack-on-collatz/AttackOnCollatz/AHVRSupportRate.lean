import AttackOnCollatz.AHVRSupportEndpoint

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace AttackOnCollatz

/-!
# Native scalar-rate closure for the AHVRPNT / Mazur Collatz spine

The project rate is the square root of `log(log X) / log X`.  Its decay is
purely analytic and should not remain an external provider in the support
closure.  This module proves that decay and exposes stronger endpoint variants
with no `CollatzRateAbsorption` hypothesis.
-/

/-- The project total-variation rate tends to zero. -/
theorem collatzRate_tendsto_zero :
    Tendsto rate atTop (𝓝 0) := by
  unfold rate
  have hbase :
      Tendsto
        (fun X : ℕ =>
          Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ))
        atTop (𝓝 0) := by
    have hlog :
        Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  simpa only [Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hbase

/-- The scalar absorption used by the Mazur contradiction is unconditional. -/
theorem native_collatzRateAbsorption : CollatzRateAbsorption := by
  intro C δ _ hδ
  have hlim :
      Tendsto (fun X : ℕ => C * rate X) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul collatzRate_tendsto_zero
  have hev : ∀ᶠ X : ℕ in atTop, C * rate X < δ :=
    hlim.eventually (Iio_mem_nhds hδ)
  exact eventually_atTop.1 hev

/-- Generic support closure with the scalar rate discharged internally. -/
theorem MAZUR_COLLATZ_SUPPORT_CLOSURE_NATIVE_RATE
    (statements : AHVRSupportStatements)
    (bridge : AHVRSupportBridge statements)
    (hMazur : MazurBadDensityGap)
    (hTV : TotalVariationBound)
    (hSupport : statements.movingBadSupportZero) :
    OrbitMinimumCollatz :=
  MAZUR_COLLATZ_SUPPORT_CLOSURE statements bridge hMazur
    native_collatzRateAbsorption hTV hSupport

/-- AHVRPNT support closure with only the substantive mathematical providers. -/
theorem AHVRPNT_MAZUR_COLLATZ_SUPPORT_CLOSURE_NATIVE_RATE
    (statements : AHVRSupportStatements)
    (bridge : AHVRSupportBridge statements)
    (hMazur : MazurBadDensityGap)
    (hVariance : FixedWindowVarianceRate)
    (hSupport : statements.movingBadSupportZero) :
    OrbitMinimumCollatz :=
  AHVRPNT_MAZUR_COLLATZ_SUPPORT_CLOSURE statements bridge hMazur
    native_collatzRateAbsorption hVariance hSupport

/-- Pole-share closure with the scalar rate discharged internally. -/
theorem AHVRPNT_MAZUR_COLLATZ_POLE_CLOSURE_NATIVE_RATE
    (statements : AHVRSupportStatements)
    (bridge : AHVRSupportBridge statements)
    (hMazur : MazurBadDensityGap)
    (hVariance : FixedWindowVarianceRate)
    (hPole : statements.badPoleShareZero) :
    OrbitMinimumCollatz :=
  AHVRPNT_MAZUR_COLLATZ_POLE_CLOSURE statements bridge hMazur
    native_collatzRateAbsorption hVariance hPole

/-- Moving masked two-point `H²` closure with the scalar rate discharged. -/
theorem AHVRPNT_MAZUR_COLLATZ_H2_CLOSURE_NATIVE_RATE
    (statements : AHVRSupportStatements)
    (bridge : AHVRSupportBridge statements)
    (hMazur : MazurBadDensityGap)
    (hVariance : FixedWindowVarianceRate)
    (hH2 : statements.maskedMovingToeplitzH2) :
    OrbitMinimumCollatz :=
  AHVRPNT_MAZUR_COLLATZ_H2_CLOSURE statements bridge hMazur
    native_collatzRateAbsorption hVariance hH2

end AttackOnCollatz
