import RamanujansPackage.Spine.Contracts

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace RamanujansPackage

theorem AX_CUTOFF_JUMP_IDENTITY (D : RSData) (X : ℕ) (t : ℝ) :
    rsResponse D X t - rsResponse D (X - 1) t =
      -(normalizedCoeff D X * jumpMode X t) + jumpResidual D X t := by
  unfold jumpResidual
  ring

theorem AX_JUMP_L1_TRIANGLE (D : RSData) (I : SafeInterval D)
    (X : ℕ) (h : JumpIntegrability D I X) :
    |normalizedCoeff D X| * intervalL1 I (jumpMode X) ≤
      intervalL1 I (rsResponse D X) +
      intervalL1 I (rsResponse D (X - 1)) +
      intervalL1 I (jumpResidual D X) := by
  have hpoint : ∀ t : ℝ,
      |normalizedCoeff D X| * |jumpMode X t| ≤
        |rsResponse D X t| + |rsResponse D (X - 1) t| +
          |jumpResidual D X t| := by
    intro t
    rw [← abs_mul]
    have he : normalizedCoeff D X * jumpMode X t =
        jumpResidual D X t -
          (rsResponse D X t - rsResponse D (X - 1) t) := by
      unfold jumpResidual
      ring
    rw [he]
    have ha := norm_sub_le (jumpResidual D X t)
      (rsResponse D X t - rsResponse D (X - 1) t)
    have hb := norm_sub_le (rsResponse D X t) (rsResponse D (X - 1) t)
    simp only [Real.norm_eq_abs] at ha hb
    linarith
  have hi := integral_mono_ae
    (h.mode.const_mul |normalizedCoeff D X|)
    ((h.current.add h.previous).add h.residual)
    (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul,
    integral_add (h.current.add h.previous) h.residual,
    integral_add h.current h.previous] at hi
  exact hi

theorem RS_COEFFICIENT_BOUND_OF_LOCAL_L1
    (D : RSData) (I : SafeInterval D)
    (A : JumpAnalysis D I) (h : RSLocalL1At D I) :
    RSCoefficientBound D := by
  obtain ⟨B, hB, hlocal⟩ := h
  obtain ⟨c, hc, hmode⟩ := A.modeLower
  obtain ⟨E, hE, herr⟩ := A.residualBound
  refine ⟨(2 * B + E) / c, div_nonneg (by positivity) hc.le, ?_⟩
  intro X hX
  apply (le_div_iff₀ hc).2
  have hx : 2 ≤ X := by omega
  have hp : 2 ≤ X - 1 := by omega
  have h1 := mul_le_mul_of_nonneg_left (hmode X hX)
    (abs_nonneg (normalizedCoeff D X))
  have h2 := AX_JUMP_L1_TRIANGLE D I X (A.integrable X hX)
  have h3 := hlocal X hx
  have h4 := hlocal (X - 1) hp
  have h5 := herr X hX
  linarith

end RamanujansPackage
