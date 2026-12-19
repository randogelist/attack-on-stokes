import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHProfile
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A harmonic envelope gives subpower growth on dyadic prefixes

Each doubling adds at most 36 to the upper bound. Bernoulli's
inequality absorbs the resulting linear function of the level.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

private theorem harmonic_block {u : ℕ → ℝ}
    (hu : ∀ k : ℕ, u k ≤ 36 / ((k : ℝ) + 1)) (M : ℕ) (hM : 0 < M) :
    (∑ k ∈ Finset.range M, u (M + k)) ≤ 36 := by
  have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  calc
    _ ≤ ∑ _k ∈ Finset.range M, 36 / (M : ℝ) := by
      refine Finset.sum_le_sum fun k _ => (hu (M + k)).trans ?_
      apply div_le_div_of_nonneg_left (by norm_num) hp
      rw [Nat.cast_add]
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    _ = 36 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']

theorem harmonic_dyadic {u : ℕ → ℝ}
    (hu : ∀ k : ℕ, u k ≤ 36 / ((k : ℝ) + 1)) (n : ℕ) :
    (∑ k ∈ Finset.range (2 ^ n), u k) ≤ 36 * ((n : ℝ) + 1) := by
  induction n with
  | zero => simpa using hu 0
  | succ n ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add, Nat.cast_succ]
    have hb := harmonic_block hu (2 ^ n) (by positivity)
    linarith only [ih, hb]

theorem harmonic_subpower {u : ℕ → ℝ}
    (hu : ∀ k : ℕ, u k ≤ 36 / ((k : ℝ) + 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∑ k ∈ Finset.range (2 ^ n), u k) ≤ C * ((2 : ℝ) ^ n) ^ ε := by
  let c := min 1 ((2 : ℝ) ^ ε - 1)
  have hc : 0 < c := lt_min zero_lt_one
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε))
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hc₂ : c ≤ (2 : ℝ) ^ ε - 1 := min_le_right _ _
  refine ⟨36 / c, by positivity, ?_⟩
  intro n
  have hlin : ((n : ℝ) + 1) * c ≤ ((2 : ℝ) ^ ε) ^ n := by
    calc
      _ ≤ 1 + (n : ℝ) * c := by linarith only [hc₁]
      _ ≤ (1 + c) ^ n := one_add_mul_le_pow (by linarith only [hc]) n
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hc₂]) n
  refine (harmonic_dyadic hu n).trans ?_
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ) ε,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), div_mul_eq_mul_div,
    le_div_iff₀ hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hlin (by norm_num)

#print axioms harmonic_dyadic
#print axioms harmonic_subpower

end Secondgen.Admission.OddURH

end
