import Spine.BandEndpoints
import Spine.ProfileGap

/-! A strict midpoint comparison across a region of separated arc fractions.
The first omitted frequency is three, and the midpoint is at least one half. -/

namespace SteklovOdd

theorem oddCosRecip_midpoint_region_pi {x z : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hsmall : x ≤ 1 / Real.pi - 1 / 6) (hsum : 1 ≤ x + z) :
    oddCosRecip x + oddCosRecip z < 2 * oddCosRecip ((x + z) / 2) := by
  have hleft := oddCosRecip_small Nat.one_pos hx
  rw [Nat.cast_one, mul_one, show (2 : ℝ) + 1 = 3 by ring] at hleft
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hcos := oddCosRecip_cosine_bound hhalf
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hcos
  have hmid : (x + z) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hsum], by linarith only [hx.2, hz.2]⟩
  have hm := oddCosRecip_monotone (Set.Ioo_subset_Icc_self hhalf) hmid
    (by linarith only [hsum])
  linarith only [hleft, hsmall, oddCosRecip_lt_one hz, hcos, hm]

theorem oddCosRecip_midpoint_region {x z : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hsmall : x ≤ 1 / 12) (hsum : 1 ≤ x + z) :
    oddCosRecip x + oddCosRecip z < 2 * oddCosRecip ((x + z) / 2) := by
  have hp := one_div_le_one_div_of_le Real.pi_pos Real.pi_le_four
  exact oddCosRecip_midpoint_region_pi hx hz (by linarith only [hsmall, hp]) hsum

end SteklovOdd
