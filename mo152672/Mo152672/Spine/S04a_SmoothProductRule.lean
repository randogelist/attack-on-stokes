import Mo152672.Main
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# S04a — smooth first-order product rule

This is the classical pointwise derivative identity used in the weak
localization bridge. It does not yet assert the distributional identity.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672
open scoped ContDiff

variable {d : ℕ}

/-- The original partialDeriv obeys the scalar product rule on smooth
functions, with its exact EuclideanSpace.single direction. -/
theorem partialDeriv_mul
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin d) :
    partialDeriv i (fun x => f x * g x) =
      fun x => partialDeriv i f x * g x + f x * partialDeriv i g x := by
  funext x
  have H := congrArg
    (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
      A (EuclideanSpace.single i (1 : ℝ)))
    (((hf.differentiable (by simp) x).hasFDerivAt.mul
      (hg.differentiable (by simp) x).hasFDerivAt).fderiv)
  simpa [partialDeriv, add_comm, mul_comm, Pi.mul_def] using H

end OMA.S_mo_152672.Spine
