import Mo152672.Main
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# S03 — exact partialIter fold-order interface

The original definition is preserved verbatim. This file records the
fold decomposition used by subsequent localization proofs. Any permutation
of coordinate derivatives must be justified separately by smoothness.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672

variable {d : ℕ}

/-- The tail fold associated with a coordinate list. -/
noncomputable def partialFold (is : List (Fin d))
    (α : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  is.foldr (fun i g => (partialDeriv i)^[α i] g) f

/-- partialIter is exactly the original finRange fold. -/
theorem partialIter_eq_partialFold (α : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    partialIter α f = partialFold (List.finRange d) α f := rfl

/-- The fold over an empty coordinate list leaves the function unchanged. -/
theorem partialFold_nil (α : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    partialFold [] α f = f := rfl

end OMA.S_mo_152672.Spine
