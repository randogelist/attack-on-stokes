import Mo152672.Spine.S01_CompactExhaustion
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# S02 — smooth plateau cutoff interface

The endpoint packages a cutoff equal to one on a neighborhood of a compact
set, with compact support contained in Ω. The construction is intended to
reuse the native finite-dimensional bump-function API.
-/

namespace OMA.S_mo_152672.Spine

open scoped ContDiff

variable {d : ℕ}
abbrev E' (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The cutoff data needed to localize a compact subset of an open set. -/
structure SmoothPlateauCutoff (Ω : Set (E' d)) (K : Set (E' d)) where
  cutoff : E' d → ℝ
  smooth : ContDiff ℝ ∞ cutoff
  compact_support : HasCompactSupport cutoff
  support_inside : tsupport cutoff ⊆ Ω
  plateau : ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, cutoff x = 1

end OMA.S_mo_152672.Spine
