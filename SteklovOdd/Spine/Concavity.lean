import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-! From the curvature estimate in BX05 to the affine sector weight in BX06. -/

namespace SteklovOdd

open Set

/-- Only continuity is required at the two extreme boundary fractions. -/
theorem reciprocal_strictConcaveOn {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 1))
    (hdd : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (deriv F) t < 0) :
    StrictConcaveOn ℝ (Icc 0 1) F := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) hF
  rw [interior_Icc]
  exact hdd

/-- The tangent at an interior fraction strictly dominates every other
point of the closed interval, including the empty and full fractions. -/
theorem reciprocal_strict_support {F : ℝ → ℝ} {a s t : ℝ}
    (hc : StrictConcaveOn ℝ (Icc 0 1) F)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hs : HasDerivAt F s a)
    (ht : t ∈ Icc (0 : ℝ) 1) (hne : t ≠ a) :
    F t < F a - a * s + s * t := by
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le, ha.2.le⟩
  rcases lt_or_gt_of_ne hne with h | h
  · have hsec := hc.lt_slope_of_hasDerivAt ht ha' h hs
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h), mul_sub, mul_comm s a] at hsec
    linarith only [hsec]
  · have hsec := hc.slope_lt_of_hasDerivAt ha' ht h hs
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h), mul_sub, mul_comm s a] at hsec
    linarith only [hsec]

/-- The intercept is positive, and the supporting inequality is sharp
only at the designated fraction. -/
theorem reciprocal_support_data {F : ℝ → ℝ} {a s : ℝ}
    (hF : ContinuousOn F (Icc 0 1))
    (hdd : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (deriv F) t < 0)
    (hzero : F 0 = 0) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hs : HasDerivAt F s a) :
    0 < F a - a * s ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      F t ≤ F a - a * s + s * t ∧
      (F t = F a - a * s + s * t ↔ t = a) := by
  have hc := reciprocal_strictConcaveOn hF hdd
  constructor
  · have h := reciprocal_strict_support (t := 0) hc ha hs ⟨le_rfl, zero_le_one⟩ ha.1.ne
    simpa only [hzero, mul_zero, add_zero] using h
  · intro t ht
    by_cases h : t = a
    · subst t
      have he : F a = F a - a * s + s * a := by
        rw [mul_comm s a, sub_add_cancel]
      exact ⟨he.le, fun _ => rfl, fun _ => he⟩
    · have hlt := reciprocal_strict_support hc ha hs ht h
      exact ⟨hlt.le, fun he => (hlt.ne he).elim, fun he => (h he).elim⟩

end SteklovOdd
