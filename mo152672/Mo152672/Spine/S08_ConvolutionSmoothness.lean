import Mo152672.Spine.S07_StrongApproxIdentity
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# S08 — smoothness of convolution with a compact smooth kernel

This wrapper exposes the native Mathlib theorem in the scalar Euclidean
setting used by the local Sobolev approximation construction.
-/

namespace OMA.S_mo_152672.Spine

open MeasureTheory
open ContinuousLinearMap
open scoped Convolution ContDiff

variable {d : ℕ}
abbrev Euc'' (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Convolution with a smooth compactly supported kernel is globally smooth
when the other factor is locally integrable. -/
theorem smoothConvolutionRight
    {f ρ : Euc'' d → ℝ}
    (hρ : HasCompactSupport ρ)
    (hf : LocallyIntegrable f (volume : Measure (Euc'' d)))
    (hρsmooth : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (f ⋆[lsmul ℝ ℝ, (volume : Measure (Euc'' d))] ρ) := by
  exact hρ.contDiff_convolution_right (L := lsmul ℝ ℝ)
    hf hρsmooth

end OMA.S_mo_152672.Spine
