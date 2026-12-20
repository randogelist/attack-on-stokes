import FRONTIER_PRIME.Spine.Kummer

/-! The two factors of m / φ(m) from the split scale and the mass bound
are absorbed by the harmonic weight U. -/

set_option autoImplicit false

namespace FrontierPrime.SW

theorem scale_le_cost {X m : ℕ} {M : ℝ} (hm : 2 ≤ m)
    (hL : 4 ≤ Real.log (X : ℝ))
    (h : Real.log (X : ℝ) ≤ 60 * ((m : ℝ) / (m.totient : ℝ)) * M) :
    splitScale X m ≤ 60 * splitCost X m * M := by
  have hm0 : 0 < m := by omega
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm0
  have ht : 0 < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm0)
  have hl : 0 < Real.log (X : ℝ) := by linarith
  let q := (m : ℝ) / (m.totient : ℝ)
  have hq : 1 ≤ q := by
    apply (one_le_div ht).mpr
    exact_mod_cast Nat.totient_le m
  have hq0 : 0 ≤ q := le_trans zero_le_one hq
  have hM : 0 ≤ M := by
    by_contra! hneg
    have hbad : 60 * q * M ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hq0) hneg.le
    exact (not_le_of_gt hl) (h.trans hbad)
  have hu : q ^ 2 ≤ U m := by
    calc
      q ^ 2 ≤ W m := pow_le_pow_right₀ hq (by decide : (2 : ℕ) ≤ 6)
      _ ≤ U m := le_add_of_nonneg_right (W_nonneg (m + 1))
  have hc := unitCost_nonneg hL 2
  calc
    splitScale X m = unitCost 2 X * (q / (m : ℝ)) * Real.log (X : ℝ) := by
      unfold splitScale unitCost
      dsimp only [q]
      field_simp <;> ring
    _ ≤ unitCost 2 X * (q / (m : ℝ)) * (60 * q * M) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg hc (div_nonneg hq0 hm'.le))
    _ = 60 * (unitCost 2 X * (q ^ 2 / (m : ℝ))) * M := by ring
    _ ≤ 60 * splitCost X m * M := by
      unfold splitCost price
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu hm'.le) hc)
          (by norm_num)) hM

end FrontierPrime.SW
