-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import CollatzPosDens.Maps.SyracuseOfInverse
import Mathlib.Tactic.Ring

/-!
# A final inverse letter with a height guarantee

Six possible exponents suffice to make the predecessor a unit modulo
three. An exponent at least four larger than the number of preceding
accelerated steps leaves every earlier state strictly above four times
the target, since an accelerated step on odd inputs grows at most twofold.
-/

@[expose] public section
namespace CollatzLocal.Passage
open CollatzPosDens

private theorem choose_mod_nine (v : ℕ) (hv : ¬ 3 ∣ v) :
    ∃ j ≤ 5, v * 2 ^ j % 9 = 4 := by
  have h : ∀ a : Fin 9, ¬ 3 ∣ a.val → ∃ j : Fin 6, a.val * 2 ^ j.val % 9 = 4 := by
    decide +kernel
  obtain ⟨j, hj⟩ := h ⟨v % 9, Nat.mod_lt _ (by decide)⟩ (show ¬ 3 ∣ v % 9 by omega)
  change (v % 9) * 2 ^ j.val % 9 = 4 at hj
  refine ⟨j.val, Nat.le_of_lt_succ j.isLt, ?_⟩
  rw [Nat.mul_mod] at hj ⊢
  rwa [Nat.mod_mod] at hj

/-- Choose the last inverse letter after reserving `r` accelerated steps. -/
theorem raised_unit {b : ℕ} (hb : Odd b) (h3 : ¬ 3 ∣ b) (r : ℕ) :
    ∃ u : ℕ, Odd u ∧ ¬ 3 ∣ u ∧ 2 ^ r * (4 * b) < u ∧ u ≤ 2 ^ (r + 9) * b ∧
      collatzAccel u = b := by
  have hv : ¬ 3 ∣ 2 ^ (r + 4) * b := by
    intro hd
    exact (by decide : ¬ 3 ∣ 2)
      (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp hd).resolve_right h3))
  obtain ⟨j, hj, hmod⟩ := choose_mod_nine _ hv
  let e := r + 4 + j
  have he : r + 4 ≤ e := Nat.le_add_right _ _
  have he' : e ≤ r + 9 := by unfold e; omega
  have hc : 2 ^ e * b % 9 = 4 := by
    rwa [show 2 ^ e * b = 2 ^ (r + 4) * b * 2 ^ j by unfold e; rw [pow_add, mul_right_comm]]
  let u := 3 * (2 ^ e * b / 9) + 1
  have hu : 3 * u + 1 = 2 ^ e * b := by
    have h := Nat.mod_add_div (2 ^ e * b) 9
    unfold u
    omega
  have ho : Odd u := by
    have hp : Even (2 ^ e * b) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right _
    obtain ⟨n, hn⟩ := hp
    rw [Nat.odd_iff]
    omega
  refine ⟨u, ho, by unfold u; omega, ?_, ?_, collatzAccel_eq_of_three_mul_add_one_eq hu hb⟩
  · have hlow : 4 * (2 ^ r * (4 * b)) ≤ 2 ^ e * b := by
      calc
        _ = 2 ^ (r + 4) * b := by rw [pow_add]; ring
        _ ≤ _ := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) he)
    have hpos : 4 ≤ 2 ^ r * (4 * b) :=
      (Nat.le_mul_of_pos_right 4 hb.pos).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos r))
    omega
  · exact (show u ≤ 2 ^ e * b by omega).trans
      (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) he'))

theorem accel_at_most_twice {a : ℕ} (ha : Odd a) : collatzAccel a ≤ 2 * a := by
  have he := two_pow_mul_collatzAccel a
  have h₁ := Nat.odd_iff.mp ha
  have h₂ := Nat.odd_iff.mp (odd_collatzAccel a)
  have hv : 1 ≤ padicValNat 2 (3 * a + 1) := by
    by_contra! hv
    rw [show padicValNat 2 (3 * a + 1) = 0 by omega, pow_zero, one_mul] at he
    omega
  have hp : 2 ≤ 2 ^ padicValNat 2 (3 * a + 1) :=
    Nat.pow_le_pow_right (show 0 < 2 by decide) hv
  have hmul := Nat.mul_le_mul_right (collatzAccel a) hp
  omega

theorem accel_growth {t : ℕ} (ht : Odd t) (r : ℕ) : collatzAccel^[r] t ≤ 2 ^ r * t := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, pow_succ, Nat.mul_assoc]
    exact (ih (odd_collatzAccel t)).trans (Nat.mul_le_mul_left _ (accel_at_most_twice ht))

/-- An endpoint above `2 ^ r * B` forces the entire incoming segment above `B`. -/
theorem before_raised {t u r B : ℕ} (ht : Odd t) (hend : collatzAccel^[r] t = u)
    (hu : 2 ^ r * B < u) {i : ℕ} (hi : i ≤ r) : B < collatzAccel^[i] t := by
  have ho : Odd (collatzAccel^[i] t) := by
    cases i with
    | zero => exact ht
    | succ i => rw [Function.iterate_succ_apply']; exact odd_collatzAccel _
  have he := accel_growth ho (r - i)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi, hend] at he
  by_contra! hle
  exact hu.not_ge (he.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le r i)) hle))

end CollatzLocal.Passage
end
