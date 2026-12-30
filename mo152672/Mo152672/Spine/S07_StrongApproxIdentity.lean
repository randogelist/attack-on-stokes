import Mo152672.Spine.S06_TranslationContinuity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# S07 — normalized compact bump approximate identity

The shrinking bump sequence is fixed explicitly. The native convolution
theorem supplies pointwise convergence for continuous functions. The
Lp-strong convergence route for general MemLp inputs remains a separate
lemma based on S06 and the integral norm estimate.
-/

namespace OMA.S_mo_152672.Spine

open MeasureTheory
open ContinuousLinearMap
open scoped Convolution

variable {d : ℕ}
abbrev Euc' (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A symmetric-scale bump with support shrinking to the origin. -/
noncomputable def sobolevBump (n : ℕ) : ContDiffBump (0 : Euc' d) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    apply (div_lt_div_iff₀ (by positivity : 0 < 2 * ((n : ℝ) + 1)) hn).2
    nlinarith

/-- The outer support radius tends to zero. -/
theorem sobolevBump_radius_tendsto :
    Filter.Tendsto (fun n => (sobolevBump (d := d) n).rOut)
      Filter.atTop (nhds 0) := by
  simpa [sobolevBump] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0))

/-- The native bump-convolution theorem gives pointwise convergence on continuous data. -/
theorem sobolevBump_convolution_tendsto
    {g : Euc' d → ℝ} (hg : Continuous g) (x₀ : Euc' d) :
    Filter.Tendsto
      (fun n =>
        (((sobolevBump (d := d) n).normed (volume : Measure (Euc' d) ) ⋆[lsmul ℝ ℝ, volume] g) x₀))
      Filter.atTop (nhds (g x₀)) := by
  exact ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure (Euc' d)))
    (sobolevBump_radius_tendsto (d := d)) hg x₀

end OMA.S_mo_152672.Spine
