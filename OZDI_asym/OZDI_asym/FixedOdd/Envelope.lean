import OZDI_asym.FixedOdd.Jets
import OZDI_asym.FixedOdd.SumComparison
import OZDI_asym.FixedOdd.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit bounds for the size and successive ratios of derivatives at three. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

def size (n : ℕ) : ℝ := ‖iteratedDeriv n riemannZeta (3 : ℂ)‖

theorem scale_pos (n : ℕ) : 0 < scale n := by
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  unfold scale
  exact div_pos hf (by positivity)

private theorem scale_step (n : ℕ) :
    2 * scale (n + 1) = ((n : ℝ) + 1) * scale n := by
  unfold scale
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ (2 : ℝ) (n + 1)]
  field_simp <;> ring

private theorem remainder_bound (n : ℕ) (hn : 20 ≤ n) :
    16 * ((n.factorial : ℝ) / 3 ^ (n + 1)) ≤ 1 / 100 * scale n := by
  have hp : ((2 : ℝ) / 3) ^ (n + 1) ≤ ((2 : ℝ) / 3) ^ 21 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hc : 16 * ((2 : ℝ) / 3) ^ (n + 1) ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 16)).trans (by norm_num)
  calc
    16 * ((n.factorial : ℝ) / 3 ^ (n + 1))
        = (16 * ((2 : ℝ) / 3) ^ (n + 1)) * scale n := by
          unfold scale
          rw [div_pow]
          field_simp <;> ring
    _ ≤ 1 / 100 * scale n := mul_le_mul_of_nonneg_right hc (scale_pos n).le

theorem size_bounds (n : ℕ) (hn : 20 ≤ n) :
    99 / 100 * scale n ≤ size n ∧ size n ≤ 101 / 100 * scale n := by
  have hsum := jet_hasSum n
  rw [jet_at_three n] at hsum
  obtain ⟨hl, hu⟩ := moment_sandwich n hn (size n) hsum
  have he := remainder_bound n hn
  unfold scale at he ⊢
  constructor <;> linarith only [hl, hu, he]

theorem ratio_bounds (n : ℕ) (hn : 20 ≤ n) :
    0 < size n ∧ (n : ℝ) ^ degreeCap n ≤ size n ∧
    1 < size (n + 1) / size n ∧ size (n + 1) / size n ≤ (n : ℝ) ∧
    9 * ((n : ℝ) / 4) ≤ 5 * (size (n + 1) / size n - 1) := by
  have hn' : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hl, hu⟩ := size_bounds n hn
  obtain ⟨hl', hu'⟩ := size_bounds (n + 1) (by omega)
  have hs := scale_pos n
  have hx : 0 < size n :=
    lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 99 / 100) hs) hl
  have hstep := scale_step n
  have hmul := mul_nonneg (sub_nonneg.mpr hn') hs.le
  have hlo : 1 + 9 / 20 * (n : ℝ) ≤ size (n + 1) / size n := by
    apply (le_div_iff₀ hx).mpr
    have h := mul_le_mul_of_nonneg_left hu
      (by positivity : (0 : ℝ) ≤ 1 + 9 / 20 * (n : ℝ))
    nlinarith only [h, hl', hstep, hmul, hs]
  have hhi : size (n + 1) / size n ≤ (n : ℝ) := by
    apply (div_le_iff₀ hx).mpr
    have h := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)
    nlinarith only [h, hu', hstep, hmul, hs]
  exact ⟨hx, (degree_growth n hn).trans hl, by linarith only [hn', hlo],
    hhi, by linarith only [hlo]⟩

end Secondgen.Admission.FixedOdd

end
