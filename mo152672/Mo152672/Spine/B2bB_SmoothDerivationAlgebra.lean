import Mo152672.Spine.B2bA_OrderedWordLeibniz
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# B2b-B — coordinate derivations on the smooth scalar subring

Totalized fderiv is not additive on arbitrary functions. Restricting
the carrier to globally smooth functions makes the differentiability
hypotheses available by construction.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672
open scoped ContDiff

variable {d : ℕ}
abbrev SmoothEuc (d : ℕ) := EuclideanSpace ℝ (Fin d) → ℝ

def smoothScalarSubring (d : ℕ) : Subring (SmoothEuc d) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ))
    exact contDiff_const
  one_mem' := by
    change ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    change ContDiff ℝ ∞ (f+g)
    exact hf.add hg
  mul_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    change ContDiff ℝ ∞ (f*g)
    exact hf.mul hg
  neg_mem' := by
    intro f hf
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ (-f)
    exact hf.neg

abbrev SmoothScalar (d : ℕ) := ↥(smoothScalarSubring d)

private theorem smoothScalar_contDiff (f : SmoothScalar d) : ContDiff ℝ ∞ f.1 :=
  f.2

/-- Coordinate differentiation preserves the smooth scalar subring. -/
noncomputable def smoothPartialDeriv (i : Fin d) :
    SmoothScalar d → SmoothScalar d :=
  fun f => ⟨partialDeriv i f.1, by
    change ContDiff ℝ ∞ (partialDeriv i f.1)
    unfold partialDeriv
    exact ((smoothScalar_contDiff f).fderiv_right (by simp)).clm_apply contDiff_const⟩

private theorem smoothPartialDeriv_add (i : Fin d)
    (f g : SmoothScalar d) :
    smoothPartialDeriv i (f + g) =
      smoothPartialDeriv i f + smoothPartialDeriv i g := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (f.1 + g.1) x (EuclideanSpace.single i (1 : ℝ)) =
    fderiv ℝ f.1 x (EuclideanSpace.single i (1 : ℝ)) +
      fderiv ℝ g.1 x (EuclideanSpace.single i (1 : ℝ))
  have H := congrArg
    (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
      A (EuclideanSpace.single i (1 : ℝ)))
    (((smoothScalar_contDiff f).differentiable (by simp) x).hasFDerivAt.add
      ((smoothScalar_contDiff g).differentiable (by simp) x).hasFDerivAt).fderiv
  simpa only [ContinuousLinearMap.add_apply] using H

private theorem smoothPartialDeriv_zero (i : Fin d) :
    smoothPartialDeriv i (0 : SmoothScalar d) = 0 := by
  apply Subtype.ext
  funext x
  simp [smoothPartialDeriv, partialDeriv]

private theorem smoothPartialDeriv_mul (i : Fin d)
    (f g : SmoothScalar d) :
    smoothPartialDeriv i (f * g) =
      smoothPartialDeriv i f * g + f * smoothPartialDeriv i g := by
  apply Subtype.ext
  funext x
  exact congrFun (partialDeriv_mul (smoothScalar_contDiff f) (smoothScalar_contDiff g) i) x

theorem smoothPartialDeriv_orderedWord_leibniz
    (w : List (Fin d)) (f g : SmoothScalar d) :
    orderedWordDeriv smoothPartialDeriv w (f * g) =
      ((orderedWordSplits w).map
        (orderedWordTerm smoothPartialDeriv f g)).sum := by
  exact orderedWord_leibniz smoothPartialDeriv
    (fun i => smoothPartialDeriv_add i)
    smoothPartialDeriv_zero
    (fun i => smoothPartialDeriv_mul i)
    w f g

end OMA.S_mo_152672.Spine
