import Mo152672.Spine.B2bA_OrderedWordLeibniz
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# B2b-B — coordinate derivations on the smooth scalar subring

Totalized fderiv is not additive on arbitrary functions. Restricting
the carrier to globally smooth functions makes the differentiability
hypotheses available by construction. The ordered-word Leibniz theorem
can then be instantiated without an invalid global additivity claim.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672
open scoped ContDiff

variable {d : ℕ}
abbrev SmoothEuc (d : ℕ) := EuclideanSpace ℝ (Fin d) → ℝ

/-- Smooth scalar functions form a subring of all scalar functions. -/
def smoothScalarSubring (d : ℕ) : Subring (SmoothEuc d) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := contDiff_const
  one_mem' := contDiff_const
  add_mem' := fun hf hg => hf.add hg
  mul_mem' := fun hf hg => hf.mul hg
  neg_mem' := fun hf => hf.neg

/-- The carrier on which all coordinate derivatives are legitimate
derivations. -/
abbrev SmoothScalar (d : ℕ) := smoothScalarSubring d

/-- Coordinate differentiation preserves the smooth scalar subring. -/
noncomputable def smoothPartialDeriv (i : Fin d) :
    SmoothScalar d → SmoothScalar d :=
  fun f =>
    ⟨partialDeriv i f.1,
      (f.2.fderiv_right (by simp)).clm_apply contDiff_const⟩

private theorem smoothPartialDeriv_add (i : Fin d)
    (f g : SmoothScalar d) :
    smoothPartialDeriv i (f + g) =
      smoothPartialDeriv i f + smoothPartialDeriv i g := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (f.1 + g.1) x (EuclideanSpace.single i (1 : ℝ)) =
    fderiv ℝ f.1 x (EuclideanSpace.single i (1 : ℝ)) +
      fderiv ℝ g.1 x (EuclideanSpace.single i (1 : ℝ))
  rw [fderiv_add
    ((f.2.differentiable (by simp) x))
    ((g.2.differentiable (by simp) x))]
  rfl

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
  exact congrFun (partialDeriv_mul f.2 g.2 i)

private theorem smoothPartialDeriv_orderedWord_leibniz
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
