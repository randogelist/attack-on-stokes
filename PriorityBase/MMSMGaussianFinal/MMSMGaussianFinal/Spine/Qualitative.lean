import MMSMGaussianFinal.Spine.Cell
import MMSMGaussianFinal.Spine.SmallBall
import MMSMGaussianFinal.Spine.CornerSupport
import MMSMGaussianFinal.Spine.CornerCopies
import MMSMGaussianFinal.Spine.CompleteCost

/-! Exact qualitative tests on the registered finite-action sets. -/

open MeasureTheory Filter GGHGaussianEmporer
open scoped Topology
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
set_option autoImplicit false

namespace MMSMGaussianFinal

universe u
variable {E : Type u} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]

/-- The spectral route uses the dyadic telescope directly at k = 2^j. -/
theorem Steps.complete_zero_of_blocks {ν : Measure E} {D : Set E}
    (h : Steps ν D) {B : ℕ → ℝ}
    (hm : Dyadic.MehlerBound B (response ν D))
    (decay : Tendsto (Dyadic.scaled B) atTop (𝓝 0)) :
    response ν D 1 = 0 := by
  have hl : ∀ j : ℕ, 2 * interaction ν D ≤ Dyadic.small (response ν D) j := by
    intro j
    simpa [Dyadic.small] using Rotation.bound h.law (2 ^ j) (by positivity)
  have hn : 0 ≤ 2 * interaction ν D := by
    unfold interaction
    exact mul_nonneg (by norm_num) (div_nonneg (response_nonneg ν D 1) (by norm_num))
  have hz := Dyadic.obstruction_zero hm decay hn hl
  unfold interaction at hz
  linarith

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- At one horizon, no quantitative comparison with the missing mass is needed.
The case split keeps the argument valid even if D already has full mass. -/
theorem null_iff_complete (D : Set E) (L : LocalBall μ D) (hq : MixLaw μ)
    (hD : MeasurableSet D) : μ Dᶜ = 0 ↔ response μ D 1 = 0 := by
  have equ := null_iff_failure_null μ D L hq
  constructor
  · exact fun hz => response_zero_of_failure_null μ D (equ.mp hz)
  · intro hv
    by_cases h : μ Dᶜ = 0
    · exact h
    · have hint := complete_integrable μ D (failure_measurable hq hD)
      exact equ.mpr (failure_null_of_response_zero μ D hint hv h)

variable (A : ActionProfile E)

theorem zero_iff_levels_null :
    ZeroDefect μ A ↔ ∀ n, μ (finiteRegularity A n)ᶜ = 0 := by
  rw [zero_iff_windows_ae μ A, ae_all_iff]
  exact forall_congr' fun _ => ae_iff

/-- The three-draw combination test uses no integral or angular hypotheses. -/
theorem zero_iff_combination (hq : MixLaw μ)
    (L : ∀ n, LocalBall μ (finiteRegularity A n)) :
    ZeroDefect μ A ↔ ∀ n, threeLaw μ (failure (finiteRegularity A n)) = 0 :=
  (zero_iff_levels_null μ A).trans (forall_congr' fun n =>
    null_iff_failure_null μ (finiteRegularity A n) (L n) hq)

/-- The six-draw response uses measurability of the finite-action events. -/
theorem zero_iff_local_resampling (hq : MixLaw μ)
    (L : ∀ n, LocalBall μ (finiteRegularity A n))
    (meas : ∀ n, MeasurableSet (finiteRegularity A n)) :
    ZeroDefect μ A ↔ ∀ n, response μ (finiteRegularity A n) 1 = 0 :=
  (zero_iff_levels_null μ A).trans (forall_congr' fun n =>
    null_iff_complete μ (finiteRegularity A n) (L n) hq (meas n))

end MMSMGaussianFinal
