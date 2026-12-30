import CollatzDeltaOne.Spine.Cut

/-! Estimate the reciprocal mass before combining the two branches. -/
namespace CollatzDeltaOne.FixedCut
open CollatzAP Inverse Finset
set_option autoImplicit false

private def src (t y : ℕ) : Finset ℕ :=
  (Icc 1 (y * 2 ^ t)).filter (fun n => orbit t n = y)

private theorem arrives {n t y : ℕ} (h : n ∈ src t y) : orbit t n = y :=
  (mem_filter.mp h).2

private theorem inside (t y : ℕ) (hy : orbit 2 y = 4) :
    src t y ⊆ layer (2 + t) := by
  intro n hn
  rw [mem_layer_iff, orbit_add, arrives hn]
  exact hy

private theorem at_node_le (t y : ℕ) (hy : 0 < y) :
    atNode t y / (y : ℝ) ≤ ∑ n ∈ src t y, (n : ℝ)⁻¹ := by
  change (∑ n ∈ src t y, factor t n) / (y : ℝ) ≤ _
  rw [Finset.sum_div]
  refine Finset.sum_le_sum ?_
  intro n hn
  have hn' : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
  have ha := affine_le t n
  rw [arrives hn] at ha
  have hc : (3 : ℝ) ^ odds t n * (n : ℝ) ≤ 2 ^ t * (y : ℝ) := by
    exact_mod_cast ha
  have hp : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  rw [factor, div_le_iff₀ hp, mul_comm (n : ℝ)⁻¹, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity : 0 < (2 : ℝ)^t) hnR).mpr
  rw [mul_comm (y : ℝ)]
  exact hc

/-- Synchronized lower bounds at 5 and 16 can use their actual denominators. -/
theorem two (t : ℕ) :
    atNode t 5 / 5 + atNode t 16 / 16 ≤ mass (2 + t) := by
  have hd : Disjoint (src t 5) (src t 16) := by
    apply Finset.disjoint_left.mpr
    intro n ha hb
    exact (by decide : (5 : ℕ) ≠ 16) ((arrives ha).symm.trans (arrives hb))
  have hs : src t 5 ∪ src t 16 ⊆ layer (2 + t) :=
    Finset.union_subset (inside t 5 (by decide)) (inside t 16 (by decide))
  have hh := add_le_add (at_node_le t 5 (by decide)) (at_node_le t 16 (by decide))
  rw [← Finset.sum_union hd] at hh
  push_cast at hh
  exact hh.trans (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n)))

end CollatzDeltaOne.FixedCut
