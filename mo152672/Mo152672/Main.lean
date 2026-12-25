import Mathlib
import Mo152672.Spine.Prefix

/-!
# Property of local Sobolev space — declaration-first prefix

This package preserves the exact public endpoint proposition from
lefttosolve2/open-math-agents/statements/mo-152672.lean.
The declaration-only pass records the proposition as mainStatement : Prop;
it does not assert a proof of that proposition.
-/

namespace OMA.S_mo_152672

open MeasureTheory
open scoped ENNReal ContDiff

/-- Partial derivative along the i-th standard basis vector. -/
noncomputable def partialDeriv {d : ℕ} (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

/-- Ordered iterated partial derivative, using the original List.finRange.foldr. -/
noncomputable def partialIter {d : ℕ} (α : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (List.finRange d).foldr (fun i g => (partialDeriv i)^[α i] g) f

/-- Distributional weak partial derivative on the open set Ω. -/
def HasWeakPartial {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u g : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d → ℕ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, g x * φ x =
      (-1 : ℝ) ^ (∑ i : Fin d, α i) * ∫ x, u x * partialIter α φ x

/-- Local Sobolev data with the prescribed weak derivative family. -/
def InWkpLoc {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (p : ℝ≥0∞) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  D 0 = u ∧
  ∀ α : Fin d → ℕ, (∑ i : Fin d, α i) ≤ k →
    HasWeakPartial Ω u (D α) α ∧
    ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsCompact V → V ⊆ Ω →
      MemLp (D α) p (volume.restrict V)

/-- Exact proposition of the frozen LeftToSolve root theorem. -/
def mainStatement : Prop :=
    ∀ (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞),
      IsOpen Ω → 1 ≤ p → p ≠ ⊤ →
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
        (D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ),
        InWkpLoc Ω k p u D →
        ∃ u_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
          (∀ n, ContDiff ℝ ∞ (u_seq n)) ∧
          ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsCompact V → V ⊆ Ω →
            ∀ α : Fin d → ℕ, (∑ i : Fin d, α i) ≤ k →
              Filter.Tendsto
                (fun n => eLpNorm
                  (fun x => partialIter α (u_seq n) x - D α x) p
                  (volume.restrict V))
                Filter.atTop (nhds 0)

#check mainStatement

end OMA.S_mo_152672
