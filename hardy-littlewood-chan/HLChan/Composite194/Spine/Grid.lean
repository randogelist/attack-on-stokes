import HLChan.Composite194.Spine.Bounds

/-! Rounding the width to a power of two and the length to a square. -/

set_option autoImplicit false

namespace MasterPackage.HardyLittlewood.Composite194

private theorem width_exists (B : ℕ) : ∃ i : ℕ, B ≤ 2 ^ i := by
  induction B with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨i + 1, ?_⟩
    rw [pow_succ]
    have hp : 0 < (2 : ℕ) ^ i := pow_pos (by decide : 0 < (2 : ℕ)) i
    omega

/-- Least power of two greater than or equal to the requested width. -/
def upperWidth (B : ℕ) : ℕ := 2 ^ Nat.find (width_exists B)

theorem width_spec (B : ℕ) (h : 1 ≤ B) :
    B ≤ upperWidth B ∧ upperWidth B ≤ 2 * B ∧ IsDyadic (upperWidth B) := by
  refine ⟨Nat.find_spec (width_exists B), ?_, ⟨Nat.find (width_exists B), rfl⟩⟩
  unfold upperWidth
  cases he : Nat.find (width_exists B) with
  | zero =>
    rw [pow_zero]
    omega
  | succ i =>
    have hi : i < Nat.find (width_exists B) := by
      rw [he]
      exact Nat.lt_succ_self i
    have hprev : ¬ B ≤ 2 ^ i := Nat.find_min (width_exists B) hi
    rw [Nat.succ_eq_add_one, pow_succ]
    omega

theorem width_eq {B : ℕ} (h : IsDyadic B) : upperWidth B = B := by
  obtain ⟨i, hi⟩ := h
  have hmin : Nat.find (width_exists B) ≤ i :=
    Nat.find_min' (width_exists B) hi.le
  apply le_antisymm
  · exact (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hmin).trans hi.symm.le
  · exact Nat.find_spec (width_exists B)

theorem dyadic_double {B : ℕ} (h : IsDyadic B) : IsDyadic (2 * B) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by rw [hi, pow_succ, Nat.mul_comm]⟩

private theorem self_le_square_nat (x : ℕ) : x ≤ x ^ 2 := by
  cases x with
  | zero => simp
  | succ n =>
    have hn : 1 ≤ n.succ := Nat.succ_pos n
    simpa only [pow_one] using pow_le_pow_right₀ hn (by decide : (1 : ℕ) ≤ 2)

private theorem root_exists (x : ℕ) : ∃ t : ℕ, x ≤ t ^ 2 :=
  ⟨x, self_le_square_nat x⟩

/-- Least natural number whose square reaches the requested length. -/
def upperRoot (x : ℕ) : ℕ := Nat.find (root_exists x)

theorem root_near (x : ℕ) : upperRoot x ^ 2 ≤ x + 2 * upperRoot x := by
  cases he : upperRoot x with
  | zero => simp
  | succ t =>
    have ht : t < upperRoot x := by
      rw [he]
      exact Nat.lt_succ_self t
    have hprev : ¬ x ≤ t ^ 2 := Nat.find_min (root_exists x) ht
    rw [Nat.succ_eq_add_one, add_sq, mul_one, one_pow]
    omega

theorem root_spec (x : ℕ) (h : 1 ≤ x) :
    x ≤ upperRoot x ^ 2 ∧ upperRoot x ^ 2 ≤ 4 * x := by
  refine ⟨Nat.find_spec (root_exists x), ?_⟩
  have hx : upperRoot x ≤ x := Nat.find_min' (root_exists x) (self_le_square_nat x)
  have hn := root_near x
  omega

theorem root_eq (t : ℕ) : upperRoot (t ^ 2) = t := by
  apply le_antisymm
  · exact Nat.find_min' (root_exists (t ^ 2)) (le_refl (t ^ 2))
  · apply le_of_not_gt
    intro hlt
    have hsq : t ^ 2 ≤ upperRoot (t ^ 2) ^ 2 := Nat.find_spec (root_exists (t ^ 2))
    exact (not_lt_of_ge hsq)
      (pow_lt_pow_left₀ hlt (Nat.zero_le _) (by decide : (2 : ℕ) ≠ 0))

end MasterPackage.HardyLittlewood.Composite194
