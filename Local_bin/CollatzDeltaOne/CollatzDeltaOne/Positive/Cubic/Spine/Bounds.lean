import CollatzDeltaOne.Positive.Cubic.Spine.Survive

/-!
The offset estimate is kept integral by clearing the denominator in
the geometric remainder. Both comparisons use fixed integer powers.
-/
namespace CollatzDeltaOne.Positive.Cubic

open CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem surviving_count {n : ℕ} (w : Word n) (hw : survives w) :
    16 * wt w ≤ 9 * n + 16 * 32 := by
  cases n with
  | zero => simp [wt]
  | succ n => exact (show survives (Fin.tail w) ∧
      16 * wt w ≤ 9 * (n+1) + 16 * 32 from hw).2

private theorem scaled_count {n : ℕ} (w : Word n) (hw : survives w) :
    3^(wt w) * 8^n ≤ 3^32 * 15^n := by
  have hc := surviving_count w hw
  have h : (3^(wt w) * 8^n)^16 ≤ (3^32 * 15^n)^16 := by
    calc
      _ = 3^(16 * wt w) * (8^16)^n := by
        rw [mul_pow, ← pow_mul 3 (wt w) 16, ← pow_mul 8 n 16, ← pow_mul 8 16 n, Nat.mul_comm (wt w) 16,
          Nat.mul_comm n 16]
      _ ≤ 3^(16*32 + 9*n) * (8^16)^n :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (3^32)^16 * (3^9 * 8^16)^n := by
        rw [pow_add, mul_pow, ← pow_mul 3 32 16, ← pow_mul 3 9 n,
          Nat.mul_comm 32 16, Nat.mul_assoc]
      _ ≤ (3^32)^16 * (15^16)^n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3^9 * 8^16 ≤ 15^16) n)
      _ = _ := by
        rw [mul_pow, ← pow_mul 15 16 n, ← pow_mul 15 n 16, Nat.mul_comm 16 n]
  by_contra! hlt
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ hlt (by positivity) (by decide))

private theorem offset_remainder {n : ℕ} (w : Word n) (hw : survives w) :
    offset w * 8^n + (8 * 3^32) * 15^n ≤ (8 * 3^32) * 16^n := by
  induction n with
  | zero => simp [offset]
  | succ n ih =>
    rw [survives] at hw
    have hc := scaled_count (Fin.tail w) hw.1
    have hb : (w 0).toNat ≤ 1 := by cases w 0 <;> decide
    have hs : 3^(wt (Fin.tail w)) * (w 0).toNat * 8^n ≤ 3^32 * 15^n :=
      (Nat.mul_le_mul_right (8^n) (mul_le_of_le_one_right (Nat.zero_le _) hb)).trans hc
    have ht := ih (Fin.tail w) hw.1
    rw [offset, pow_succ 8, pow_succ 15, pow_succ 16]
    calc
      _ = 16 * (offset (Fin.tail w) * 8^n) +
          8 * (3^(wt (Fin.tail w)) * (w 0).toNat * 8^n) +
          (8 * 3^32) * (15^n * 15) := by ring
      _ ≤ 16 * (offset (Fin.tail w) * 8^n) +
          8 * (3^32 * 15^n) + (8 * 3^32) * (15^n * 15) :=
        add_le_add (add_le_add le_rfl (Nat.mul_le_mul_left 8 hs)) le_rfl
      _ = 16 * (offset (Fin.tail w) * 8^n + (8 * 3^32) * 15^n) := by ring
      _ ≤ 16 * ((8 * 3^32) * 16^n) := Nat.mul_le_mul_left 16 ht
      _ = _ := by ring

theorem offset_bound {n : ℕ} (w : Word n) (hw : survives w) :
    offset w ≤ (8 * 3^32) * 2^n := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (8 : ℕ)^n)
  calc
    _ ≤ offset w * 8^n + (8 * 3^32) * 15^n := Nat.le_add_right _ _
    _ ≤ (8 * 3^32) * 16^n := offset_remainder w hw
    _ = _ := by
      rw [Nat.mul_assoc (8 * 3^32) (2^n) (8^n), ← mul_pow,
        show (2 : ℕ) * 8 = 16 by decide]

theorem digit_bound {n q : ℕ} (w : Word n) (hw : survives w) (hq : 20*q ≤ n) :
    3^(wt w+q) ≤ 3^32 * 2^n := by
  have hc := surviving_count w hw
  have h : (3^(wt w+q))^80 ≤ (3^32 * 2^n)^80 := by
    calc
      _ = 3^((wt w + q)*80) := (pow_mul _ _ _).symm
      _ ≤ 3^(32*80 + 49*n) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (3^32)^80 * (3^49)^n := by rw [pow_add, pow_mul, pow_mul]
      _ ≤ (3^32)^80 * (2^80)^n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3^49 ≤ 2^80) n)
      _ = _ := by
        rw [mul_pow, ← pow_mul 2 80 n, ← pow_mul 2 n 80, Nat.mul_comm 80 n]
  by_contra! hlt
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ hlt (by positivity) (by decide))

end CollatzDeltaOne.Positive.Cubic
