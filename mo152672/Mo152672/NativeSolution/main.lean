import Mo152672.NativeSolution.Spine.Sobolev
import Mo152672.Main

/-!
# MO-152672

The statement below follows statements/mo-152672.lean from
lefttosolve2/open-math-agents, revision b3a7abf56dc82c3ba0c7f2b664eb97812bfc1731.
The proof uses the native Mathlib theorem. The four checks below compare the
definitions by reduction, including the precise order of partial derivatives.
-/

namespace OMA.S_mo_152672

open MeasureTheory
open scoped ENNReal ContDiff

example (d : ℕ) : @partialDeriv d = @Mo152672.NativeSolution.partialDeriv d := rfl
example (d : ℕ) : @partialIter d = @Mo152672.NativeSolution.partialIter d := rfl
example (d : ℕ) : @HasWeakPartial d = @Mo152672.NativeSolution.HasWeakPartial d := rfl
example (d : ℕ) : @InWkpLoc d = @Mo152672.NativeSolution.InWkpLoc d := rfl

theorem main :
    ∀ (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞),
      IsOpen Ω → 1 ≤ p → p ≠ ⊤ →
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
        (D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ),
        InWkpLoc Ω k p u D →
        ∃ u_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
          (∀ n, ContDiff ℝ ∞ (u_seq n)) ∧
          ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsCompact V → V ⊆ Ω →
            ∀ α : Fin d → ℕ, ∑ i : Fin d, α i ≤ k →
              Filter.Tendsto
                (fun n => eLpNorm (fun x => partialIter α (u_seq n) x - D α x) p
                  (volume.restrict V))
                Filter.atTop (nhds 0) :=
  Mo152672.NativeSolution.smooth_approximation

example : mainStatement := main

#print axioms OMA.S_mo_152672.main

end OMA.S_mo_152672
