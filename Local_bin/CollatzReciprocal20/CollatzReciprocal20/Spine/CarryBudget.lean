import CollatzReciprocal20.Spine.Sparse

/-! A carry has at most twelve nonzero values. This geometric estimate
uses only natural numbers, including the reciprocal error K. -/

namespace CollatzRS20
open Finset
set_option maxHeartbeats 2000000

def recordBudget : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _+1, 0 => 1
  | g+1, J+1 => recordBudget g (J+1) + 12 * recordBudget g J

theorem recordBudget_le (g J : ℕ) :
    2^g * recordBudget g J ≤ 24^J * 3^g := by
  induction g generalizing J with
  | zero =>
    rw [recordBudget, pow_zero, pow_zero, mul_one, mul_one]
    exact Nat.succ_le_of_lt (by positivity)
  | succ g ih =>
    cases J with
    | zero =>
      rw [recordBudget, mul_one, pow_zero, one_mul]
      exact Nat.pow_le_pow_left (by decide) _
    | succ J =>
      rw [recordBudget]
      calc
        _ = 2 * (2^g * recordBudget g (J+1)) + 24 * (2^g * recordBudget g J) := by
          rw [pow_succ 2 g]; ring
        _ ≤ 2 * (24^(J+1) * 3^g) + 24 * (24^J * 3^g) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_left _ (ih _))
        _ = _ := by rw [pow_succ 24 J, pow_succ 3 g]; ring

private theorem geometric_margin (g : ℕ) : (g+3)*3^g ≤ 3*4^g := by
  induction g with
  | zero => decide
  | succ g ih =>
    calc
      _ = ((g+1+3)*3) * 3^g := by rw [pow_succ 3 g]; ring
      _ ≤ (4*(g+3)) * 3^g := Nat.mul_le_mul_right _ (by omega)
      _ = 4*((g+3)*3^g) := by ring
      _ ≤ 4*(3*4^g) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ 4 g]; ring

/-- With g+3 test positions take L = 4^g fresh pairs. -/
theorem recordBudget_fits {g K J : ℕ} (hg : 27 * K * 24^J ≤ g+3) :
    K * recordBudget (g+3) J ≤ 2^g := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^(g+3) by positivity)
  calc
    _ = K * (2^(g+3) * recordBudget (g+3) J) := by ring
    _ ≤ K * (24^J * 3^(g+3)) := Nat.mul_le_mul_left _ (recordBudget_le _ _)
    _ = (27 * K * 24^J) * 3^g := by rw [pow_add 3 g 3]; ring
    _ ≤ (g+3) * 3^g := Nat.mul_le_mul_right _ hg
    _ ≤ 3 * 4^g := geometric_margin g
    _ ≤ 8 * 4^g := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(g+3) * 2^g := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, pow_add 2 g 3, two_mul, pow_add 2 g g]
      ring

theorem sparse_budget {g K J b : ℕ} (hg : 27 * K * 24^J ≤ g+3) (hb : ¬4 ∣ b)
    (records : Finset ℕ) (hc : records.card ≤ recordBudget (g+3) J) :
    K * (sparseWords (4^g) (g+3) b records).card ≤ 4^(4^g) := by
  apply sparse_block_bound (by omega) hb
  · rw [show 2*(g+3)-3 = 2*g+3 by omega, pow_add 2 (2*g) 3, pow_mul]
    change 2*4^g < 4^g * 8
    have hp : 0 < (4:ℕ)^g := by positivity
    omega
  · have hh := (Nat.mul_le_mul_left K hc).trans (recordBudget_fits hg)
    refine (Nat.pow_le_pow_left hh 2).trans ?_
    rw [← pow_mul, Nat.mul_comm g 2, pow_mul]
    exact Nat.le_succ _

end CollatzRS20
