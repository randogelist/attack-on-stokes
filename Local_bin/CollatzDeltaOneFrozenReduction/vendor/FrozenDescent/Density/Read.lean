/- Adapted from Level.Descent.Density.Read by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Pack

/-! The value and the derivative at 1 from the first two digits in base B − 1. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival

def stockRead (p q n C : ℕ) : ℕ :=
  let z := pack p q (C + 1) n % (C * C)
  q * (z / C) + p * (z % C) - p * n * (z % C)

variable {p q n C : ℕ}

private theorem power_mod (C j : ℕ) :
    (C + 1) ^ j ≡ 1 + j * C [MOD C * C] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [pow_succ]
    refine (ih.mul_right (C + 1)).trans ?_
    rw [show (1 + j * C) * (C + 1) = 1 + (j + 1) * C + j * (C * C) by ring]
    exact Nat.modEq_iff_dvd.mpr (by
      push_cast
      exact ⟨-(j : ℤ), by ring⟩)

private theorem sum_mod (A : Finset ℕ) (n C : ℕ) :
    ∑ x ∈ A, (C + 1) ^ oddCount x n ≡
        A.card + (∑ x ∈ A, oddCount x n) * C [MOD C * C] := by
  induction A using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a A ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, sum_insert ha]
    exact ((power_mod C _).add ih).trans (by unfold Nat.ModEq; congr 1; ring)

theorem stock_eq (hq : 0 < q) (hc : (n + 1) * 2 ^ n < C) :
    stock p q n = stockRead p q n C := by
  let A := ballot p q n
  have h1 : 2 ^ n < C := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hc
  have hC : 0 < C := (Nat.zero_le _).trans_lt h1
  have ha : A.card ≤ 2 ^ n := (card_filter_le _ _).trans_eq (card_range _)
  have hj : ∑ x ∈ A, oddCount x n < C := by
    have hl (x n : ℕ) : oddCount x n ≤ n := by
      induction n with
      | zero => simp [oddCount]
      | succ n ih => rw [oddCount]; omega
    have hs : ∑ x ∈ A, oddCount x n ≤ ∑ _x ∈ A, n := sum_le_sum fun _ _ => hl _ _
    simp only [sum_const, smul_eq_mul] at hs
    apply lt_of_le_of_lt hs
    rw [mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ _) ha) hc
  have hr : A.card + (∑ x ∈ A, oddCount x n) * C < C * C := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right C hj)
    rw [Nat.succ_mul]
    have := ha.trans_lt h1
    omega
  have hit : pack p q (C + 1) n % (C * C) = A.card + (∑ x ∈ A, oddCount x n) * C := by
    rw [pack_eq hq (Nat.lt_succ_of_lt h1)]
    exact (show _ = _ from sum_mod A n C).trans (Nat.mod_eq_of_lt hr)
  unfold stockRead
  simp only [hit, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hC,
    Nat.div_eq_of_lt (ha.trans_lt h1), Nat.mod_eq_of_lt (ha.trans_lt h1), zero_add]
  have he : stock p q n + p * n * A.card = q * ∑ x ∈ A, oddCount x n + p * A.card := by
    rw [stock, show ballot p q n = A from rfl, show p * n * A.card =
      ∑ _x ∈ A, p * n by simp [mul_comm], show p * A.card = ∑ _x ∈ A, p by simp [mul_comm],
      mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    exact Nat.sub_add_cancel
      ((on_line (show x ∈ ballot p q n from hx)).trans (Nat.le_add_right _ _))
  omega

end CollatzLocal.Descent
end
