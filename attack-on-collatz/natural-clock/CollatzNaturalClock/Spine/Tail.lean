import CollatzNaturalClock.Spine.Mass

namespace CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 800000

theorem odd_mono (z : ℕ) {i j : ℕ} (h : i ≤ j) :
    oddCount z i ≤ oddCount z j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    change oddCount z i ≤ oddCount z j + site z j % 2
    exact ih.trans (Nat.le_add_right _ _)

theorem odd_lip (z : ℕ) {i j : ℕ} (h : i ≤ j) :
    oddCount z j ≤ oddCount z i + (j-i) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    change oddCount z j + site z j % 2 ≤ oddCount z i + (j+1-i)
    omega

private theorem tail_powers {B r q : ℕ}
    (h : 20 * q ≤ 20 * (B+4) + 11 * r) :
    8 ^ r * 3 ^ q ≤ cap B * 15 ^ r := by
  have hp : ((3 : ℕ) ^ q) ^ 20 ≤ (3 ^ (B+4)) ^ 20 * (3 ^ 11) ^ r := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he (a : ℕ) : (a ^ r) ^ 20 = (a ^ 20) ^ r := by
    rw [← pow_mul, Nat.mul_comm r 20, pow_mul]
  have hc : (8 : ℕ) ^ 20 * 3 ^ 11 ≤ 15 ^ 20 := by decide
  apply (Nat.pow_le_pow_iff_left (by decide : (20 : ℕ) ≠ 0)).mp
  rw [cap, mul_pow, mul_pow]
  calc
    _ ≤ (8 ^ r) ^ 20 * ((3 ^ (B+4)) ^ 20 * (3 ^ 11) ^ r) :=
      Nat.mul_le_mul_left _ hp
    _ = (3 ^ (B+4)) ^ 20 * (8 ^ 20 * 3 ^ 11) ^ r := by
      rw [he 8, mul_pow ((8 : ℕ) ^ 20) (3 ^ 11) r]
      exact mul_left_comm _ _ _
    _ ≤ (3 ^ (B+4)) ^ 20 * (15 ^ 20) ^ r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc r)
    _ = _ := by rw [he 15]

/-- At the last controlled pair use the test. Beyond that point
    even counting every remaining input as odd leaves geometric decay. -/
theorem tail_bound {e B m d z : ℕ} (ht : test e B m d m z) (i : ℕ) (hi : i ≤ 2*m) :
    8^(2*m-i) * 3^(oddCount z (2*m) - oddCount z i) ≤ cap B * 15^(2*m-i) := by
  let j := min (97*m/100) ((2*m-i)/2)
  have hj : j ≤ 97*m/100 := min_le_left _ _
  have hpair : j ≤ (2*m-i)/2 := min_le_right _ _
  have hcut : i ≤ 2*(m-j) := by omega
  have hslack : 9*(2*m-i) ≤ 19*j + 80 := by
    unfold j
    rcases le_total (97*m/100) ((2*m-i)/2) with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega
  have htj := ht.2.2.1 j hj
  unfold tailOnes at htj
  have hlip := odd_lip z hcut
  apply tail_powers
  omega

end CollatzNaturalClock.BX106
