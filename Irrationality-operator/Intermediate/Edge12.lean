import Intermediate.CubicFamilyCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! E12 proves strict decrease of each concrete summand as the integer
base increases. This independent edge imports no other edge or bridge.
Native build evidence is separate from this source. -/

namespace IrrationalityOperator.Intermediate

private theorem e12_positive_pow_lt (b c : ℝ) (hb : 0 < b) (hbc : b < c)
    (n : ℕ) : b^(n + 1) < c^(n + 1) := by
  have hc : 0 < c := hb.trans hbc
  induction n with
  | zero => simpa only [Nat.zero_add, pow_one] using hbc
  | succ n ih =>
    calc
      b^(n + 1 + 1) = b^(n + 1) * b := pow_succ _ _
      _ < c^(n + 1) * b := mul_lt_mul_of_pos_right ih hb
      _ ≤ c^(n + 1) * c :=
        mul_le_mul_of_nonneg_left hbc.le (pow_nonneg hc.le _)
      _ = c^(n + 1 + 1) := (pow_succ _ _).symm

theorem E12_cubic_base_pow_lt (b c j : ℕ) (hb : 2 ≤ b) (hbc : b < c) :
    (b : ℝ)^(3^j) < (c : ℝ)^(3^j) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbcR : (b : ℝ) < (c : ℝ) := by exact_mod_cast hbc
  have hbpos : 0 < (b : ℝ) := by linarith
  have hexp : 1 ≤ 3^j := Nat.succ_le_iff.mpr (by positivity)
  have hp := e12_positive_pow_lt (b : ℝ) (c : ℝ) hbpos hbcR (3^j - 1)
  simpa only [Nat.sub_add_cancel hexp] using hp

/-- Increasing the base strictly decreases every cubic lacunary summand. -/
theorem E12_cubic_term_lt (b c j : ℕ) (hb : 2 ≤ b) (hbc : b < c) :
    seriesTerm (fun _ : ℕ => 1) (lacunaryB c 3 1 1) j <
      seriesTerm (fun _ : ℕ => 1) (lacunaryB b 3 1 1) j := by
  have hpower := E12_cubic_base_pow_lt b c j hb hbc
  simp only [seriesTerm, lacunaryB, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_pow, one_mul]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  simpa only [one_mul, add_lt_add_iff_right] using hpower

end IrrationalityOperator.Intermediate
