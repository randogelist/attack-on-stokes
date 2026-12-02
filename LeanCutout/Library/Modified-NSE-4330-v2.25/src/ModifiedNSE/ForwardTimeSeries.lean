import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Differentiation of a convergent series on the closed forward half-line. -/

set_option autoImplicit false

namespace ModifiedNSE.ForwardTimeSeries
open Set Filter
open scoped Topology

/-- A summable uniform bound on the right derivatives controls every difference
quotient by the mean value inequality. The series can be differentiated even at zero. -/
theorem hasDerivWithinAt_tsum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ι → ℝ → E}
    (h : ∀ i t, 0 ≤ t → HasDerivWithinAt (f i) (f' i t) (Ici 0) t)
    (B : ι → ℝ) (hB : Summable B) (hb : ∀ i t, 0 ≤ t → ‖f' i t‖ ≤ B i)
    (hsum : ∀ t, 0 ≤ t → Summable (fun i => f i t)) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => ∑' i, f i r) (∑' i, f' i t) (Ici 0) t := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  let S := (Ici (0 : ℝ)) \ {t}
  have hi (i : ι) : Tendsto (slope (f i) t) (𝓝[S] t) (𝓝 (f' i t)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (h i t ht)
  have hbound : ∀ᶠ y in 𝓝[S] t, ∀ i : ι, ‖slope (f i) t y‖ ≤ B i := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    intro i
    have hy' : y ∈ Ici (0 : ℝ) ∧ y ∉ ({t} : Set ℝ) := hy
    have hne : y ≠ t := hy'.2
    have hp : 0 < ‖y - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hdiff : ‖f i y - f i t‖ ≤ B i * ‖y - t‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (h i) (hb i)
        (convex_Ici (0 : ℝ)) ht hy'.1
    rw [slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
    exact (div_le_iff₀ hp).mpr hdiff
  have H := tendsto_tsum_of_dominated_convergence
    (f := fun y i => slope (f i) t y) (g := fun i => f' i t) hB hi hbound
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y ∈ Ici (0 : ℝ) ∧ y ∉ ({t} : Set ℝ) := hy
  simp only [slope_def_module]
  rw [((hsum y hy'.1).sub (hsum t ht)).tsum_const_smul,
    (hsum y hy'.1).tsum_sub (hsum t ht)]

end ModifiedNSE.ForwardTimeSeries
