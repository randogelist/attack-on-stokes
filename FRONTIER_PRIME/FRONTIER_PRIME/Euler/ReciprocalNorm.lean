import FRONTIER_PRIME.Euler.ReciprocalMetric
import FRONTIER_PRIME.Euler.FrameVolume

/-! Division by a generator of the principal product of the different and
two ideals accounts for the shift of the log-unit coordinates. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

theorem quotient_logs {a : 𝓞 K} (ha : a ≠ 0) {b : K} (hb : b ≠ 0)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hN : ((Algebra.norm ℤ a).natAbs : ℝ) = c * c') :
    normalizedLogs (b / (a : K)) c⁻¹ = normalizedLogs b c' - centeredVector K a := by
  have ha' : (a : K) ≠ 0 := (Subalgebra.coe_eq_zero _).not.mpr ha
  have he (w : InfinitePlace K) :
      Real.log (w (b / (a : K))) - Real.log c⁻¹ / (Module.finrank ℚ K : ℝ) =
      (Real.log (w b) - Real.log c' / (Module.finrank ℚ K : ℝ)) -
      (Real.log (w (a : K)) - Real.log ((Algebra.norm ℤ a).natAbs : ℝ) /
        (Module.finrank ℚ K : ℝ)) := by
    rw [map_div₀, Real.log_div (InfinitePlace.pos_iff.mpr hb).ne'
      (InfinitePlace.pos_iff.mpr ha').ne', Real.log_inv, hN, Real.log_mul hc.ne' hc'.ne']
    ring
  exact Prod.ext (funext fun i => he ((Fintype.equivFin (RealPlaceIndex K)).symm i).val)
    (funext fun i => he ((Fintype.equivFin (ComplexPlaceIndex K)).symm i).val)

def reciprocalPoint (u : PlaceVector K) (c : ℝ) (a : 𝓞 K) (b : K) :=
  flatten K (conjugateMixed K (scaleMixed K (-u) c⁻¹ (mixedEmbedding K (b / (a : K)))))

theorem reciprocalPoint_injective (u : PlaceVector K) (c : ℝ) {a : 𝓞 K} (ha : a ≠ 0) :
    Function.Injective (reciprocalPoint K u c a) := by
  have ha' : (a : K) ≠ 0 := (Subalgebra.coe_eq_zero _).not.mpr ha
  intro b b' he
  have h : b / (a : K) = b' / (a : K) :=
    mixedEmbedding_injective K ((scaleMixed K (-u) c⁻¹).injective
      (conjugateMixed_injective K ((flatten K).injective he)))
  rw [div_eq_mul_inv, div_eq_mul_inv] at h
  exact mul_right_cancel₀ (inv_ne_zero ha') h

theorem reciprocalPoint_norm {a : 𝓞 K} (ha : a ≠ 0)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hN : ((Algebra.norm ℤ a).natAbs : ℝ) = c * c')
    {u v : PlaceVector K} (hu : u + v = -centeredVector K a) (b : K) :
    ‖reciprocalPoint K u c a b‖ = ‖flatten K (scaleMixed K v c' (mixedEmbedding K b))‖ := by
  unfold reciprocalPoint
  rw [conjugateMixed_norm]
  by_cases hb : b = 0
  · simp [hb]
  have ha' : (a : K) ≠ 0 := (Subalgebra.coe_eq_zero _).not.mpr ha
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [normal_square K _ _ (div_ne_zero hb ha'), normal_square K _ _ hb,
    quotient_logs K ha hb hc hc' hN]
  apply congrArg minkowskiSquare
  rw [sub_eq_add_neg, ← hu]
  abel

theorem dual_scale (C : ClassGroup (𝓞 K)) :
    ((Algebra.norm ℤ (dualElement K C)).natAbs : ℝ) =
    classScale K (fieldDelta K) C * classScale K (fieldDelta K) (dualClass K C) := by
  have he : (Algebra.norm ℤ (dualElement K C)).natAbs = _ :=
    (Classical.choose_spec (dual_generator K C)).2.2
  rw [he, Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, classScale, classScale,
    exp_fieldDelta, mul_mul_mul_comm (Real.sqrt _), ← sq, Real.sq_sqrt (abs_nonneg _)]
  ring

end
end FrontierPrime.Expanded.IdealOrbit
