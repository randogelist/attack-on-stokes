import Spine.SharpProfile
import Spine.SineScaling
import Spine.RightScaling
import Spine.FifthSine

/-! A scale comparison for the first cosine deficit near the right
endpoint. Its derivative changes sign once at the two-thirds scale. -/

namespace SteklovOdd

open Set

noncomputable def scaleDefect (k r : ℝ) : ℝ :=
  r - Real.sin r - 3 * (k * r - Real.sin (k * r))

theorem hasDerivAt_scaleDefect (k r : ℝ) :
    HasDerivAt (scaleDefect k) ((1 - Real.cos r) - 3 * k * (1 - Real.cos (k * r))) r := by
  have he : (1 - Real.cos r) - 3 * (k * 1 - Real.cos (k * r) * (k * 1)) =
      (1 - Real.cos r) - 3 * k * (1 - Real.cos (k * r)) := by ring
  rw [← he]
  exact ((hasDerivAt_id' r).sub (Real.hasDerivAt_sin r)).sub
    ((((hasDerivAt_id' r).const_mul k).sub ((hasDerivAt_id' r).const_mul k).sin).const_mul 3)

theorem scaleDefect_slope (k : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, (1 - Real.cos r) - 3 * k * (1 - Real.cos (k * r)) =
      (scaleDefect k b - scaleDefect k a) / (b - a) := by
  have hc : Continuous (scaleDefect k) :=
    continuous_iff_continuousAt.mpr fun r => (hasDerivAt_scaleDefect k r).continuousAt
  exact exists_hasDerivAt_eq_slope (scaleDefect k)
    (fun r => (1 - Real.cos r) - 3 * k * (1 - Real.cos (k * r))) hab
    hc.continuousOn (fun r _ => hasDerivAt_scaleDefect k r)

theorem scaleDefect_nonneg_of_deriv {k b : ℝ} (hb : 0 < b)
    (h : ∀ r ∈ Icc (0 : ℝ) b, 3 * k * (1 - Real.cos (k * r)) ≤ 1 - Real.cos r) :
    0 ≤ scaleDefect k b := by
  obtain ⟨r, hr, he⟩ := scaleDefect_slope k hb
  have hd := sub_nonneg.mpr (h r ⟨hr.1.le, hr.2.le⟩)
  rw [he, le_div_iff₀ (sub_pos.mpr hb), zero_mul,
    show scaleDefect k 0 = 0 by simp [scaleDefect], sub_zero] at hd
  exact hd

/-- Beyond π/2 the derivative is nonpositive. The direct calculation at
3π/5 therefore suffices for the entire second interval. -/
theorem scaleDefect_two_thirds {b : ℝ} (hb : 0 < b) (hu : b ≤ 3 * Real.pi / 5) :
    0 ≤ scaleDefect (2 / 3) b := by
  rcases le_or_gt b (Real.pi / 2) with h | h
  · exact scaleDefect_nonneg_of_deriv hb
      (fun r hr => cosine_scale_right_half ⟨hr.1, hr.2.trans h⟩)
  have he : 0 ≤ scaleDefect (2 / 3) (3 * Real.pi / 5) := sub_nonneg.mpr fifth_defect
  rcases hu.lt_or_eq with hlt | rfl
  · obtain ⟨r, hr, heq⟩ := scaleDefect_slope (2 / 3) hlt
    have hd := sub_nonpos.mpr (cosine_scale_right_reverse (r := r) ⟨(h.trans hr.1).le, hr.2.le⟩)
    rw [heq, div_le_iff₀ (sub_pos.mpr hlt), zero_mul, sub_nonpos] at hd
    exact he.trans hd
  · exact he

theorem cosine_deficit_eq (x : ℝ) :
    (1 - cosineFraction x) * Real.pi =
      Real.pi * (1 - x) - Real.sin (Real.pi * (1 - x)) := by
  rw [cosineFraction, sub_mul, add_mul, div_mul_cancel₀ _ Real.pi_pos.ne',
    mul_sub, mul_one, Real.sin_pi_sub]
  ring

/-- The factor 3 is precisely the one needed to absorb the upper bound
on F(x) and the strict full-circle bound on F(z). -/
theorem midpoint_of_scaleDefect {x z k : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1)
    (hm : 1 - k * (1 - x) ≤ (x + z) / 2)
    (hs : 0 ≤ scaleDefect k (Real.pi * (1 - x))) :
    oddCosRecip x + oddCosRecip z < 2 * oddCosRecip ((x + z) / 2) := by
  let t := 1 - k * (1 - x)
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    have hp := mul_pos hk.1 (sub_pos.mpr hx.2)
    have hlt := mul_lt_mul_of_pos_left (sub_lt_self (1 : ℝ) hx.1) hk.1
    unfold t
    constructor <;> linarith only [hp, hlt, hk.2]
  have hdef : 3 * (1 - cosineFraction t) ≤ 1 - cosineFraction x := by
    apply le_of_mul_le_mul_right _ Real.pi_pos
    rw [mul_assoc, cosine_deficit_eq, cosine_deficit_eq,
      show Real.pi * (1 - t) = k * (Real.pi * (1 - x)) by unfold t; ring]
    exact sub_nonneg.mp hs
  have hmid : (x + z) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨ht.1.le.trans hm, by linarith only [hx.2, hz.2]⟩
  have hlow := (oddCosRecip_sandwich ht).1.trans
    (oddCosRecip_monotone (Ioo_subset_Icc_self ht) hmid hm)
  linarith only [hdef, hlow, oddCosRecip_sharper_bound hx, oddCosRecip_lt_one hz]

/-- The left fraction is arbitrary. The right fraction is in the last
tenth of the remaining interval. -/
theorem oddCosRecip_midpoint_tenth {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hs : 10 * (1 - z) ≤ 1 - x) :
    oddCosRecip x + oddCosRecip z < 2 * oddCosRecip ((x + z) / 2) := by
  refine midpoint_of_scaleDefect (k := 11 / 20) hx hz ⟨by linarith, by linarith⟩
    (by linarith only [hs]) ?_
  have hp := mul_pos Real.pi_pos (sub_pos.mpr hx.2)
  have hu : Real.pi * (1 - x) ≤ Real.pi := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_self 1 hx.1.le) Real.pi_pos.le
  exact scaleDefect_nonneg_of_deriv hp (fun r hr => cosine_scale_half ⟨hr.1, hr.2.trans hu⟩)

/-- The last third of the remaining interval suffices once the left
fraction has reached two fifths. -/
theorem oddCosRecip_midpoint_third {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hlo : 2 / 5 ≤ x) (hs : 3 * (1 - z) ≤ 1 - x) :
    oddCosRecip x + oddCosRecip z < 2 * oddCosRecip ((x + z) / 2) := by
  refine midpoint_of_scaleDefect (k := 2 / 3) hx hz ⟨by linarith, by linarith⟩
    (by linarith only [hs]) ?_
  apply scaleDefect_two_thirds (mul_pos Real.pi_pos (sub_pos.mpr hx.2))
  have h := mul_le_mul_of_nonneg_left hlo Real.pi_pos.le
  linarith only [h]

end SteklovOdd
