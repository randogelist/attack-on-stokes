import CollatzDeltaOne.ShortCut.Prefix.Spine.Fast

/-! Integer comparison for a fixed block multiplier. All powers with
large exponents remain symbolic in the arithmetic proofs. -/
namespace CollatzDeltaOne.ShortCut.Prefix
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem double_le_power (l : ℕ) (hl : 1 ≤ l) : 2*l ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ]
    omega

/-- The factor 5 is admissible since 99 * 5 * 11 < 3 * 2000. -/
theorem strict_budget (q l m : ℕ) (hl : 1 ≤ l) (hm : m ≤ 5 * 2^(q*l)) :
    99 * (2*l)^q * m * 11 < 3 * (2000 * 4^(q*l)) := by
  have hn : (2*l)^q ≤ 2^(q*l) := by
    rw [Nat.mul_comm q l, pow_mul]
    exact Nat.pow_le_pow_left (double_le_power l hl) q
  have he : (2:ℕ)^(q*l) * 2^(q*l) = 4^(q*l) := by
    rw [← mul_pow, show (2:ℕ)*2 = 4 by decide]
  calc
    _ ≤ 99 * 2^(q*l) * (5 * 2^(q*l)) * 11 :=
      Nat.mul_le_mul_right 11 (Nat.mul_le_mul (Nat.mul_le_mul_left 99 hn) hm)
    _ = 5445 * (2^(q*l) * 2^(q*l)) := by ring
    _ = 5445 * 4^(q*l) := by rw [he]
    _ < 3 * (2000 * 4^(q*l)) := by
      have hp : 0 < (4:ℕ)^(q*l) := pow_pos (by decide) _
      omega

theorem budget_bound (q l m : ℕ) (hl : 1 ≤ l) (hm : m ≤ 5 * 2^(q*l)) :
    99 * (2*l)^q * m * 11 ≤ 3 * (2000 * 4^(q*l)) :=
  (strict_budget q l m hl hm).le

theorem small_budget (q l m : ℕ) (hl : 1 ≤ l) (hm : m ≤ 5) :
    99 * (2*l)^q * m * 11 ≤ 3 * (2000 * 4^(q*l)) := by
  apply budget_bound q l m hl
  have hp : 0 < (2:ℕ)^(q*l) := pow_pos (by decide) _
  omega

theorem budget_of_le_q (q l m : ℕ) (hl : 1 ≤ l) (hm : m ≤ q) :
    99 * (2*l)^q * m * 11 ≤ 3 * (2000 * 4^(q*l)) := by
  apply budget_bound q l m hl
  have hq : q ≤ q*l := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hl
  have hp : q*l < (2:ℕ)^(q*l) := Nat.lt_two_pow_self
  omega

theorem budget_pow40 (l m : ℕ) (hl : 1 ≤ l) (hm : m ≤ 2^40) :
    99 * (2*l)^(2^40 : ℕ) * m * 11 ≤ 3 * (2000 * 4^((2^40 : ℕ)*l)) :=
  budget_of_le_q (2^40) l m hl hm

/-- Compare exponents without constructing the multiplier 2^k. -/
theorem budget_shift (q l k : ℕ) (hl : 1 ≤ l) (hk : k ≤ q*l+2) :
    99 * (2*l)^q * 2^k * 11 ≤ 3 * (2000 * 4^(q*l)) := by
  apply budget_bound q l (2^k) hl
  calc
    (2:ℕ)^k ≤ 2^(q*l+2) := Nat.pow_le_pow_right (by decide) hk
    _ = 4 * 2^(q*l) := by rw [pow_add]; ring
    _ ≤ 5 * 2^(q*l) := Nat.mul_le_mul_right _ (by decide : 4 ≤ 5)

theorem budget_shift_small (q l k : ℕ) (hl : 1 ≤ l) (hk : k ≤ q) :
    99 * (2*l)^q * 2^k * 11 ≤ 3 * (2000 * 4^(q*l)) := by
  have hq : q ≤ q*l := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hl
  exact budget_shift q l k hl (by omega)

end CollatzDeltaOne.ShortCut.Prefix
