import KTheta6N.Spine.KTArchSetup
import KTheta6N.Spine.KTArchAndreief

section CompactDeterminantIntegral

open MeasureTheory Set Finset Polynomial

namespace KTheta.Stage3.Arch

/-- Exact Andreief identity for the evaluated compact pencil. -/
theorem evaluated_det_eq_integral (n : ℕ) :
    (Gram.evaluated n KTheta.xi).det =
      (1 / ((6*n).factorial : ℝ)) *
        ∫ y : Fin (6*n) → ℝ, configuration n y
          ∂(Measure.pi fun _ : Fin (6*n) => μpos) := by
  let f : Fin (6*n) → ℝ → ℝ := fun i y => (y^2)^(i:ℕ)
  let g : Fin (6*n) → ℝ → ℝ :=
    fun j y => (y^2)^(j:ℕ) * KTheta.Positive.density n y
  have hentry : Gram.evaluated n KTheta.xi =
      Matrix.of fun i j => ∫ y, f i y * g j y ∂μpos := by
    ext i j
    rw [KTheta.Positive.evaluated_entry]
    change (∫ y in Ioi 0, KTheta.Positive.integrand n ((i:ℕ)+(j:ℕ)) y) = _
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    rw [KTheta.Positive.integrand_eq]
    dsimp [f, g]
    ring
  have hfg : ∀ i j, Integrable (fun y => f i y * g j y) μpos := by
    intro i j
    have h := (KTheta.Positive.compact_moment n ((i:ℕ)+(j:ℕ))).1
    refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
    rw [KTheta.Positive.integrand_eq]
    dsimp [f, g]
    ring
  rw [hentry, andreief f g hfg]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h1 : (Matrix.of fun i j => f i (y j)).det =
      (Matrix.vandermonde fun j => y j ^ 2).det := by
    rw [← Matrix.det_transpose (Matrix.vandermonde _)]
    refine congrArg Matrix.det ?_
    ext i j
    simp [f, Matrix.vandermonde, Matrix.transpose_apply]
  have h2 : (Matrix.of fun i j => g i (y j)).det =
      (∏ j, KTheta.Positive.density n (y j)) *
        (Matrix.vandermonde fun j => y j ^ 2).det := by
    have heq : (Matrix.of fun i j => g i (y j)) =
        Matrix.of fun i j => KTheta.Positive.density n (y j) *
          (Matrix.of fun i j => f i (y j)) i j := by
      ext i j
      simp [f, g]
      ring
    rw [heq, Matrix.det_mul_row, h1]
  change (Matrix.of fun i j => f i (y j)).det *
    (Matrix.of fun i j => g i (y j)).det = configuration n y
  rw [h1, h2]
  unfold configuration
  ring

/-- Exact integral formula for the SAME `rawValue` as the audited root. -/
theorem rawValue_eq_integral (n : ℕ) :
    KTheta.rawValue n = (Family.scale n : ℝ) *
      ((1 / ((6*n).factorial : ℝ)) *
        ∫ y : Fin (6*n) → ℝ, configuration n y
          ∂(Measure.pi fun _ : Fin (6*n) => μpos)) := by
  unfold KTheta.rawValue
  rw [Family.eval_F_eq_scale, Gram.eval_delta, evaluated_det_eq_integral]

end KTheta.Stage3.Arch

end CompactDeterminantIntegral
