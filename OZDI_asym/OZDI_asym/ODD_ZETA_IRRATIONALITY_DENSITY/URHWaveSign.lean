import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.OddRowModel
import Mathlib.Tactic.LinearCombination

/-! Eventual alternation of every nontrivial perturbation in the two-wave model. -/

noncomputable section

namespace Secondgen.Admission.OddURH

open Anchored OZDIAsym.OddDensity Filter

private theorem signed_wave_neg (j : ℕ) :
    (-1 : ℝ) ^ j * wave (2 * Real.pi) j < 0 := by
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1) = -1 := by
    rw [← pow_add, show j + (j + 1) = 2 * j + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hf : 0 < ((2 * j + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * j + 2)
  rw [Anchored.wave, ← mul_div_assoc, ← mul_assoc, hsign]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (pow_pos Real.two_pi_pos _)) hf

private theorem wave_factor_large (k : ℕ) (a : ℝ) :
    ∀ᶠ j : ℕ in atTop, a < (2 : ℝ) ^ (2 * j + 2) - 2 ^ (2 * k + 2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (a + (2 : ℝ) ^ (2 * k + 2))
  filter_upwards [eventually_ge_atTop N] with j hj
  rw [lt_sub_iff_add_lt]
  refine hN.trans ?_
  have h : N < (2 : ℕ) ^ (2 * j + 2) :=
    lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self : 2 * j + 2 < 2 ^ (2 * j + 2))
  exact_mod_cast h

private theorem signed_factor (k : ℕ) {c t : ℝ} (hc : c ≠ 0) :
    ∃ b : ℝ, ∀ᶠ j : ℕ in atTop,
      0 < b * (c + t * ((2 : ℝ) ^ (2 * j + 2) - 2 ^ (2 * k + 2))) := by
  by_cases ht : t = 0
  · refine ⟨c, Eventually.of_forall fun j => ?_⟩
    rw [ht, zero_mul, add_zero, ← sq]
    exact sq_pos_of_ne_zero hc
  · refine ⟨t, ?_⟩
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    filter_upwards [wave_factor_large k (-(t * c) / t ^ 2)] with j hj
    have h := (div_lt_iff₀ ht2).mp hj
    linear_combination h

/-- After removing the alternating sign, the perturbation eventually has
a fixed strict sign. This includes the case of a zero direction coefficient. -/
theorem wave_tail_sign (k : ℕ) {c t : ℝ} (hc : c ≠ 0) :
    ∃ s : ℝ, ∀ᶠ j : ℕ in atTop,
      0 < s * ((-1 : ℝ) ^ j * (model k c t j - centered j)) := by
  obtain ⟨b, hb⟩ := signed_factor k (t := t) hc
  refine ⟨-b, ?_⟩
  filter_upwards [hb] with j hj
  calc
    0 < -(b * (c + t * ((2 : ℝ) ^ (2 * j + 2) - 2 ^ (2 * k + 2)))) *
        ((-1 : ℝ) ^ j * wave (2 * Real.pi) j) :=
          mul_pos_of_neg_of_neg (neg_neg_of_pos hj) (signed_wave_neg j)
    _ = -b * ((-1 : ℝ) ^ j * (model k c t j - centered j)) := by
          rw [model, direction_factor]
          ring

#print axioms wave_tail_sign

end Secondgen.Admission.OddURH

end
