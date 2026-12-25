import Mo152672.Spine.B2bB_SmoothDerivationAlgebra

/-!
# B2b-D — smooth coordinate derivatives commute

This adapts the project's native LocalizedDatum.commD proof to the
frozen EuclideanSpace.single coordinate directions. Only smooth
functions are involved; no commutation of weak derivative data is used.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672
open scoped ContDiff

variable {d : ℕ}
abbrev SmoothEucD (d : ℕ) := EuclideanSpace ℝ (Fin d) → ℝ

/-- Smooth coordinate derivatives commute pointwise. -/
theorem smoothPartialDeriv_comm
    (f : SmoothScalar d) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (partialDeriv j f.1) x =
      partialDeriv j (partialDeriv i f.1) x := by
  let e (k : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  let eval (k : Fin d) :
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (e k)
  have hd :
      DifferentiableAt ℝ (fderiv ℝ f.1) x := by
    exact ((f.2.contDiffAt (x := x)).fderiv_right
      (m := 1) (by decide)).differentiableAt (by decide)
  have he (k l : Fin d) :
      partialDeriv k (partialDeriv l f.1) x =
        fderiv ℝ (fderiv ℝ f.1) x (e k) (e l) := by
    have hc := (eval l).hasFDerivAt.comp x hd.hasFDerivAt
    have h := congrArg (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
      A (e k)) hc.fderiv
    exact h
  rw [he i j, he j i]
  exact ((f.2.contDiffAt (x := x)).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; decide)).eq _ _

end OMA.S_mo_152672.Spine
