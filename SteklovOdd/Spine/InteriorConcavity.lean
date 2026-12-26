import Spine.ProfileGap
import Spine.CosineBound
import Spine.ProfileOrder
import Spine.WeakSupport

/-! For this profile, concavity on the interior already controls both
endpoint fractions. The comparison with the diagonal prevents a jump up
at one. A downward extension at zero preserves concavity. -/

namespace SteklovOdd

open Set

private theorem right_endpoint_slope
    (hc : ConcaveOn ℝ (Ioo 0 1) oddCosRecip)
    {x y z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hz : z ≤ 1) (hxy : x < y) (hyz : y < z) :
    (oddCosRecip z - oddCosRecip y) / (z - y) ≤
      (oddCosRecip y - oddCosRecip x) / (y - x) := by
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hxy, hyz.trans_le hz⟩
  rcases hz.lt_or_eq with h | rfl
  · exact hc.slope_anti_adjacent hx ⟨hy.1.trans hyz, h⟩ hxy hyz
  let s := (oddCosRecip y - oddCosRecip x) / (y - x)
  have hs : 0 ≤ s := div_nonneg
    (sub_nonneg.mpr (oddCosRecip_monotone ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy.le))
    (sub_nonneg.mpr hxy.le)
  rw [oddCosRecip_one, div_le_iff₀ (sub_pos.mpr hyz)]
  change 1 - oddCosRecip y ≤ s * (1 - y)
  apply le_of_not_gt
  intro hlt
  have hmax : max y (oddCosRecip y + s * (1 - y)) < 1 :=
    max_lt hyz (by linarith only [hlt])
  obtain ⟨t, hmt, ht⟩ := exists_between hmax
  obtain ⟨hyt, hlow⟩ := max_lt_iff.mp hmt
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hy.1.trans hyt, ht⟩
  have hu : oddCosRecip t - oddCosRecip y ≤ s * (t - y) :=
    (div_le_iff₀ (sub_pos.mpr hyt)).mp (hc.slope_anti_adjacent hx ht' hxy hyt)
  have hm : s * (t - y) ≤ s * (1 - y) :=
    mul_le_mul_of_nonneg_left (by linarith only [ht]) hs
  linarith only [hu, hm, hlow, lt_oddCosRecip ht']

/-- The extension requires no additional endpoint regularity assumption. -/
theorem oddCosRecip_concaveOn_closed
    (hc : ConcaveOn ℝ (Ioo 0 1) oddCosRecip) :
    ConcaveOn ℝ (Icc 0 1) oddCosRecip := by
  apply concaveOn_of_slope_anti_adjacent (convex_Icc 0 1)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hxy, hyz.trans_le hz.2⟩
  rcases hx.1.lt_or_eq with h | h
  · exact right_endpoint_slope hc ⟨h, hxy.trans hy.2⟩ hz.2 hxy hyz
  rw [← h, oddCosRecip_zero, sub_zero, sub_zero]
  let s := (oddCosRecip z - oddCosRecip y) / (z - y)
  change s ≤ oddCosRecip y / y
  apply le_of_not_gt
  intro hlt
  have hp := (oddCosRecip_bounds hy).1
  have hs := (div_pos hp hy.1).trans hlt
  have hd : oddCosRecip y / s < y := by
    rw [div_lt_iff₀ hs, mul_comm]
    exact (div_lt_iff₀ hy.1).mp hlt
  obtain ⟨u, hlu, huy⟩ := exists_between hd
  have hu := (div_pos hp hs).trans hlu
  have ht : y - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr huy, (sub_lt_self _ hu).trans hy.2⟩
  have hty := sub_lt_self y hu
  have hb : s * (y - (y - u)) ≤ oddCosRecip y - oddCosRecip (y - u) :=
    (le_div_iff₀ (sub_pos.mpr hty)).mp (right_endpoint_slope hc ht hz.2 hty hyz)
  rw [sub_sub_cancel, mul_comm] at hb
  exact (not_lt_of_ge (hb.trans (sub_le_self _ (oddCosRecip_bounds ht).1.le)))
    ((div_lt_iff₀ hs).mp hlu)

theorem oddCosRecip_concave_iff :
    ConcaveOn ℝ (Icc 0 1) oddCosRecip ↔ ConcaveOn ℝ (Ioo 0 1) oddCosRecip :=
  ⟨fun h => h.subset Ioo_subset_Icc_self (convex_Ioo 0 1), oddCosRecip_concaveOn_closed⟩

/-- If the interior profile is concave, the quantitative loss of cosine
mass keeps its slope strictly positive up to every interior point. -/
theorem oddCosRecip_secant_lower (hc : ConcaveOn ℝ (Ioo 0 1) oddCosRecip)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    (1 - cosineFraction y) / (3 * (1 - y)) ≤
      (oddCosRecip y - oddCosRecip x) / (y - x) := by
  have ha : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.trans_lt hxy, hy⟩
  have h := (oddCosRecip_concaveOn_closed hc).slope_anti_adjacent
    ⟨hx, (hxy.trans hy).le⟩ ⟨zero_le_one, le_rfl⟩ hxy hy
  rw [oddCosRecip_one] at h
  refine le_trans ?_ h
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (by linarith only [(oddCosRecip_sandwich ha).2])
    (sub_nonneg.mpr hy.le)

theorem oddCosRecip_strictMono_of_concave (hc : ConcaveOn ℝ (Ioo 0 1) oddCosRecip) :
    StrictMonoOn oddCosRecip (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases hy.2.lt_or_eq with h | h
  · have ha : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hxy, h⟩
    have hl := oddCosRecip_secant_lower hc hx.1 hxy h
    have hp := (div_pos (sub_pos.mpr (cosineFraction_bounds ha).2)
      (mul_pos (by linarith : (0 : ℝ) < 3) (sub_pos.mpr h))).trans_le hl
    rw [lt_div_iff₀ (sub_pos.mpr hxy), zero_mul] at hp
    exact sub_pos.mp hp
  · rw [h, oddCosRecip_one]
    rcases hx.1.lt_or_eq with h0 | h0
    · exact oddCosRecip_lt_one ⟨h0, hxy.trans_le h.le⟩
    · rw [← h0, oddCosRecip_zero]
      exact zero_lt_one

end SteklovOdd
