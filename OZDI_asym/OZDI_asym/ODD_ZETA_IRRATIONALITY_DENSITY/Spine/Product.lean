import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Induction on the largest index keeps the sum of the relative losses below one half. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.OddDensity

def loss (j : ℕ) : ℝ := (11 / 40 : ℝ) * (4 / 9 : ℝ) ^ (j - 1)

/-- One minus the first n terms of the geometric loss bound. -/
private def reserve (n : ℕ) : ℝ :=
  101 / 200 + 99 / 200 * (4 / 9 : ℝ) ^ n

private theorem reserve_step (n j : ℕ) (hn : n ≤ j - 1) :
    reserve (n + 1) ≤ (1 - loss j) * reserve n := by
  have hp : (4 / 9 : ℝ) ^ n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hr : reserve n ≤ 1 := by
    unfold reserve
    linarith only [hp]
  have hl : 0 ≤ loss j := by unfold loss; positivity
  have hs : loss j ≤ (11 / 40 : ℝ) * (4 / 9 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hr hl
  calc
    reserve (n + 1) = reserve n - (11 / 40 : ℝ) * (4 / 9 : ℝ) ^ n := by
      unfold reserve
      rw [pow_succ]
      ring
    _ ≤ (1 - loss j) * reserve n := by linarith only [hs, hm]

private theorem product_reserve (x : ℕ → ℝ) (J : Finset ℕ)
    (hpos : ∀ j ∈ J, 1 ≤ j)
    (h : ∀ j ∈ J, (1 - loss j) * (2 : ℝ) ^ (2 * j + 3) ≤ (1 - x j) / x j) :
    reserve J.card * (2 : ℝ) ^ (J.card ^ 2 + 4 * J.card) ≤
      ∏ j ∈ J, (1 - x j) / x j := by
  induction J using Finset.induction_on_max with
  | empty => norm_num [reserve]
  | insert j J hlt ih =>
    have hj : j ∉ J := fun hj => lt_irrefl j (hlt j hj)
    have hmem : j ∈ insert j J := Finset.mem_insert_self _ _
    have hjpos := hpos j hmem
    have hsub : ∀ i ∈ J, i ∈ insert j J :=
      fun i hi => Finset.mem_insert.mpr (Or.inr hi)
    have hpos' : ∀ i ∈ J, 1 ≤ i := fun i hi => hpos i (hsub i hi)
    have hi := ih hpos' (fun i hi => h i (hsub i hi))
    have hinc : J ⊆ Finset.Ico 1 j :=
      fun i hi => Finset.mem_Ico.mpr ⟨hpos' i hi, hlt i hi⟩
    have hc := Finset.card_le_card hinc
    rw [Nat.card_Ico] at hc
    have he : 2 * (J.card + 1) + 3 ≤ 2 * j + 3 := by omega
    have hl : 0 ≤ 1 - loss j := by
      have hp : (4 / 9 : ℝ) ^ (j - 1) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      unfold loss
      linarith only [hp]
    have hfactor :
        (1 - loss j) * (2 : ℝ) ^ (2 * (J.card + 1) + 3) ≤ (1 - x j) / x j :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he) hl).trans (h j hmem)
    have hnonneg : 0 ≤ (1 - x j) / x j :=
      (mul_nonneg hl (by positivity)).trans hfactor
    have hpow : (J.card + 1) ^ 2 + 4 * (J.card + 1) =
        (2 * (J.card + 1) + 3) + (J.card ^ 2 + 4 * J.card) := by ring
    rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, hpow, pow_add]
    calc
      _ ≤ ((1 - loss j) * reserve J.card) *
          ((2 : ℝ) ^ (2 * (J.card + 1) + 3) * 2 ^ (J.card ^ 2 + 4 * J.card)) :=
        mul_le_mul_of_nonneg_right (reserve_step J.card j hc) (by positivity)
      _ = ((1 - loss j) * (2 : ℝ) ^ (2 * (J.card + 1) + 3)) *
          (reserve J.card * 2 ^ (J.card ^ 2 + 4 * J.card)) := by ring
      _ ≤ _ := mul_le_mul hfactor hi (by unfold reserve; positivity) hnonneg

theorem product_lower (x : ℕ → ℝ) (J : Finset ℕ)
    (hpos : ∀ j ∈ J, 1 ≤ j)
    (h : ∀ j ∈ J, (1 - loss j) * (2 : ℝ) ^ (2 * j + 3) ≤ (1 - x j) / x j) :
    (2 : ℝ) ^ (J.card ^ 2 + 4 * J.card) / 2 < ∏ j ∈ J, (1 - x j) / x j := by
  have hr : (1 / 2 : ℝ) < reserve J.card := by
    have hp : 0 ≤ (4 / 9 : ℝ) ^ J.card := by positivity
    unfold reserve
    linarith only [hp]
  calc
    _ = (1 / 2 : ℝ) * 2 ^ (J.card ^ 2 + 4 * J.card) := by ring
    _ < reserve J.card * 2 ^ (J.card ^ 2 + 4 * J.card) :=
      mul_lt_mul_of_pos_right hr (by positivity)
    _ ≤ _ := product_reserve x J hpos h

end Secondgen.Admission.OZDIAsym.OddDensity

end
