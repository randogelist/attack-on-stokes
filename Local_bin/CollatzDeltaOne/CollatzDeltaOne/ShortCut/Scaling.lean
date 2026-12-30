import CollatzDeltaOne.Spine.Statement

/-! Arithmetic for the shorter inverse cut. All three exponents are
parameters until the final application in Transfer. -/
namespace CollatzDeltaOne.ShortCut.Scaling
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem lin_pow (l : ℕ) (hl : 1 ≤ l) :
    2 * (l : ℝ) ≤ (2:ℝ)^l := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h : l = 0
    · subst l
      norm_num
    have hu := ih (by omega)
    have ht : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    rw [pow_succ, Nat.cast_succ]
    linarith only [hu, ht]

private theorem reserve_le (q l d : ℕ) (hl : 1 ≤ l) (hd : d+7 ≤ q*l) :
    99/1000 * ((2*(l:ℝ))^q / 4^(q*l)) ≤ (1/1000 : ℝ) / 2^d := by
  have hn : (2*(l:ℝ))^q ≤ (2:ℝ)^(q*l) := by
    rw [Nat.mul_comm q l, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (lin_pow l hl) q
  have hs : (99:ℝ)*2^d ≤ 2^(q*l) := by
    calc
      _ ≤ (2:ℝ)^d * 2^7 := by
        rw [mul_comm (99:ℝ)]
        exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2:ℝ)^(d+7) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd
  have he : (2:ℝ)^(q*l) * 2^(q*l) = 4^(q*l) := by
    rw [← mul_pow, show (2:ℝ)*2 = 4 by norm_num]
  have hc := (mul_le_mul hn hs (by positivity) (by positivity)).trans_eq he
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity : 0 < (4:ℝ)^(q*l))
    (by positivity : 0 < (2:ℝ)^d)]
  linarith only [hc]

private theorem depth_le (s q l : ℕ) (hl : 1 ≤ l) (hq : 2*s+7 ≤ q) :
    2*(s*l)+7 ≤ q*l := by
  calc
    _ ≤ (2*s)*l + 7*l := by rw [← Nat.mul_assoc]; omega
    _ = (2*s + 7)*l := (Nat.add_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hq

theorem at_power (s q a : ℕ) (hq : 2*s+7 ≤ q) :
    (99/1000 : ℝ) * ((2*((3^a : ℕ) : ℝ))^q / 4^(q * 3^a)) ≤
      (1/1000 : ℝ) / 2^(2*(s * 3^a)) := by
  have hl : 1 ≤ (3:ℕ)^a := one_le_pow₀ (by decide : (1:ℕ) ≤ 3)
  exact reserve_le q (3^a) (2*(s * 3^a)) hl (depth_le s q (3^a) hl hq)

end CollatzDeltaOne.ShortCut.Scaling
