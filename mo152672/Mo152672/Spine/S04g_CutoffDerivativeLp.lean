import Mo152672.Spine.S04f_BoundedSmoothCoefficient
import Mo152672.Main

/-!
# S04g — compact smooth cutoff derivatives are bounded and in L-infinity

The derivative is the original partialDeriv in the frozen endpoint.
Compact support is inherited from the cutoff through the native
fderiv-support lemma; continuity follows from smoothness.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672
open MeasureTheory
open scoped ContDiff ENNReal

variable {d : ℕ}
abbrev EucS04g (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Every first coordinate derivative of a smooth compactly supported
cutoff is continuous and compactly supported. -/
theorem partialDeriv_cutoff_hasCompactSupport
    {χ : EucS04g d → ℝ}
    (hχ : HasCompactSupport χ) (hχsmooth : ContDiff ℝ ∞ χ)
    (i : Fin d) :
    HasCompactSupport (partialDeriv i χ) := by
  exact hχ.fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))

/-- The first coordinate derivative of a smooth compact cutoff is in
L-infinity on every finite-measure region. -/
theorem partialDeriv_cutoff_memLp_top
    {μ : Measure (EucS04g d)} [IsFiniteMeasure μ]
    {χ : EucS04g d → ℝ}
    (hχ : HasCompactSupport χ) (hχsmooth : ContDiff ℝ ∞ χ)
    (i : Fin d) :
    MemLp (partialDeriv i χ) ∞ μ := by
  have hcont : Continuous (partialDeriv i χ) :=
    ((hχsmooth.fderiv_right (by simp)).clm_apply contDiff_const).continuous
  have hcompact := partialDeriv_cutoff_hasCompactSupport hχ hχsmooth i
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous hcont
  exact continuous_memLp_top_of_bound hcont (max C 0)
    (fun x => (hC x).trans (le_max_left _ _))

end OMA.S_mo_152672.Spine
