import LanglandsAssembly.GrandRHTaylorObstruction
import LanglandsAssembly.GrandRHNativeAAUR

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace LanglandsAssembly
namespace GrandRHPoleRegularization

open GrandRHArithmeticSkeleton GrandRHAxiomTransport
  GrandRHPrimeTail GrandRHCayleyGeometry GrandRHTaylorObstruction
  GrandRHNativeCircle GrandRHNativeAAUR

/-!
# Actual holomorphic pole regularization, preserving the arithmetic germ

The literal total-function product Q(s)*L(s) may take the wrong value at
a pole of L. A genuine holomorphic regularization agrees with that product
where there is no pole, but need not agree at the removed singularity.

The arithmetic Taylor coefficient is taken at s=3, so germ agreement
there is sufficient. The already-compiled Taylor obstruction applies
to the genuine regularized function. No new custom axiom is declared.
-/

/-- Logarithmic-derivative Taylor coefficients depend only on the local
germ of the original function at zero. -/
theorem logarithmicTaylor_congr_germ {F G : ℂ → ℂ}
    (h : F =ᶠ[𝓝 (0 : ℂ)] G) (k : ℕ) :
    logarithmicTaylor F k = logarithmicTaylor G k := by
  have hlog :
      (fun w : ℂ => deriv F w / F w) =ᶠ[𝓝 (0 : ℂ)]
        (fun w : ℂ => deriv G w / G w) := by
    filter_upwards [h.deriv, h] with w hd hv
    change deriv F w = deriv G w at hd
    change F w = G w at hv
    change deriv F w / F w = deriv G w / G w
    rw [hd, hv]
  unfold logarithmicTaylor
  rw [hlog.iteratedDeriv_eq k]

/-- Holomorphic continuation of the pole-regularized Cayley function.
Only the Taylor germ and actual open-strip values need match the
literal product. Removed poles on the strip boundary need not match. -/
structure CayleyHolomorphicContinuation (A : AutomorphicData) where
  regularized : A.Datum → ℂ → ℂ
  analytic : ∀ D : A.Datum,
    AnalyticOnNhd ℂ (regularized D) (Metric.ball 0 1)
  centerNonzero : ∀ D : A.Datum, regularized D 0 ≠ 0
  centerGerm : ∀ D : A.Datum,
    regularized D =ᶠ[𝓝 (0 : ℂ)] cayleyRegularized A D
  stripAgreement : ∀ (D : A.Datum) (w : ℂ),
    ‖w‖ < 1 →
    (1 : ℝ) / 2 < (primeCayley w).re →
    (primeCayley w).re < 1 →
    regularized D w = cayleyRegularized A D w

theorem continuation_taylor_eq (A : AutomorphicData)
    (P : CayleyHolomorphicContinuation A) (D : A.Datum) (k : ℕ) :
    logarithmicTaylor (P.regularized D) k = taylorCoefficient A D k := by
  calc
    _ = logarithmicTaylor (cayleyRegularized A D) k :=
      logarithmicTaylor_congr_germ (P.centerGerm D) k
    _ = _ := logarithmicTaylor_eq_registered A D k

/-- An actual right-half strip zero maps to a zero of the genuine
holomorphic continuation. No value at a removed pole is used. -/
theorem continuation_rightZeroReadout (A : AutomorphicData)
    (P : CayleyHolomorphicContinuation A)
    (D : A.Datum) (ρ : ℂ) (hρ : NontrivialZero A D ρ)
    (hr : (1 : ℝ) / 2 < ρ.re) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ P.regularized D w = 0 := by
  let w := inversePrimeCayley ρ
  have hw : ‖w‖ < 1 := inversePrimeCayley_norm_lt_one ρ hr
  have hs : primeCayley w = ρ := primeCayley_inverse ρ hr
  have hright : (1 : ℝ) / 2 < (primeCayley w).re := by
    rw [hs]
    exact hr
  have hleft : (primeCayley w).re < 1 := by
    rw [hs]
    exact hρ.2.1
  refine ⟨w, hw, ?_⟩
  rw [P.stripAgreement D w hw hright hleft]
  change regularizedL A D (primeCayley w) = 0
  rw [hs]
  unfold regularizedL
  rw [hρ.2.2, mul_zero]

/-- The actual Taylor obstruction survives removal of poles using
only equality of the original germ at the expansion center. -/
theorem taylorObstruction_of_continuation (A : AutomorphicData)
    (P : CayleyHolomorphicContinuation A) : TaylorObstruction A := by
  intro D ρ hρ hr
  obtain ⟨w, hw, hzero⟩ := continuation_rightZeroReadout A P D ρ hρ hr
  obtain ⟨b, hb, hbad⟩ :=
    logarithmicTaylor_obstruction_of_diskZero (P.regularized D)
      (P.analytic D) (P.centerNonzero D) w hw hzero
  refine ⟨b, hb, ?_⟩
  intro C hC
  obtain ⟨k, hk⟩ := hbad C hC
  rw [continuation_taylor_eq A P D k] at hk
  exact ⟨k, hk⟩

/-- Compatibility adapter: the earlier literal-product interface is
a special case of the continuation interface. -/
def continuation_of_cayleyAnalyticData (A : AutomorphicData)
    (P : CayleyAnalyticData A) : CayleyHolomorphicContinuation A where
  regularized := cayleyRegularized A
  analytic := P.analytic
  centerNonzero := P.centerNonzero
  centerGerm := fun _ => Filter.EventuallyEq.rfl
  stripAgreement := fun _ _ _ _ _ => rfl

/-- Pole-aware receiver through the already compiled weighted-L2 spine.
ExponentialTail is still an explicit premise here, allowing this module
to be checked independently of the pending finite-envelope extension. -/
theorem GRAND_RH_COMPLETED_FROM_CONTINUATION_AND_WEIGHTED_L2
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (P : CayleyHolomorphicContinuation A)
    (tail : ExponentialTail A)
    (h : AutomorphicWeightedL2 A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2 A C U coverage tail
    (taylorObstruction_of_continuation A P) h

/-- Pole-aware receiver through the compiled AAUR operator spine. -/
theorem GRAND_RH_COMPLETED_FROM_CONTINUATION_AND_AAUR
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (P : CayleyHolomorphicContinuation A)
    (tail : ExponentialTail A)
    (h : AutomorphicAAUR A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_AAUR A C U coverage tail
    (taylorObstruction_of_continuation A P) h

end GrandRHPoleRegularization
end LanglandsAssembly
