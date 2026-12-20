import Mathlib

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

noncomputable section

def trivialTerm (n j : ℕ) : ℝ :=
  1 / (((n : ℝ) ^ (2 * j + 1)) * (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1))

private theorem trivial_nonneg (n j : ℕ) : 0 ≤ trivialTerm n j := by
  unfold trivialTerm
  positivity

private theorem trivial_step (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    trivialTerm n j ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (1 : ℝ) ≤ (n : ℝ) ^ (2 * j + 1) := by
    simpa using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hn' (2 * j + 1)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hleft : (j : ℝ) + 2 ≤ (n : ℝ) ^ (2 * j + 1) * (2 * (j : ℝ) + 2) := by
    have h := mul_le_mul_of_nonneg_right hp (show 0 ≤ 2 * (j : ℝ) + 2 by positivity)
    rw [one_mul] at h
    exact le_trans (by linarith only [hj]) h
  calc
    trivialTerm n j ≤ 1 / (((j : ℝ) + 2) * ((j : ℝ) + 1)) := by
      unfold trivialTerm
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul hleft (by linarith only [hj]) (by positivity) (by positivity)
    _ = 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
      field_simp <;> ring

private theorem trivial_partial (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (∑ j ∈ Finset.range k, trivialTerm n j) ≤ 1 - 1 / ((k : ℝ) + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    linarith only [ih, trivial_step n hn k]

private theorem trivial_partial_le_one (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (∑ j ∈ Finset.range k, trivialTerm n j) ≤ 1 :=
  (trivial_partial n hn k).trans (sub_le_self _ (by positivity))

theorem trivial_summable (n : ℕ) (hn : 1 ≤ n) : Summable (trivialTerm n) :=
  summable_of_sum_range_le (trivial_nonneg n) (trivial_partial_le_one n hn)

theorem trivial_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ (∑' j : ℕ, trivialTerm n j) ∧ (∑' j : ℕ, trivialTerm n j) ≤ 1 :=
  ⟨tsum_nonneg (trivial_nonneg n),
    Real.tsum_le_of_sum_range_le (trivial_nonneg n) (trivial_partial_le_one n hn)⟩

end

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
