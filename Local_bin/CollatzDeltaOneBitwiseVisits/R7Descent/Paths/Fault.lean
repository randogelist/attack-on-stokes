-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Rare
public import R7Descent.Paths.Tails
public import Mathlib.Data.Nat.Sqrt

/-! Testing all forward faults at a scale with the same two binary lengths. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open scoped Classical

variable {x t a k n r : ℕ}

theorem fourth_root (hk : 2 ^ 40 ≤ k) (hn : k ^ 2 ≤ n) :
    2 ^ 20 ≤ Nat.sqrt k ∧ Nat.sqrt k ^ 4 ≤ n ∧ 2 ^ 80 ≤ n := by
  refine ⟨Nat.le_sqrt'.mpr (by rw [← pow_mul]; exact hk), ?_, ?_⟩
  · rw [show 4 = 2 * 2 by rfl, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' k) 2).trans hn
  · exact (Nat.pow_le_pow_left hk 2).trans hn

theorem fault_balance (hr : 8 ≤ Nat.sqrt k) (ht : 0 < lengthAt k x) (hf : Fault k x) :
    ¬ Balanced (Nat.sqrt k) (lengthAt k x) (oddCount x (lengthAt k x)) := by
  rcases hf with h|h
  · have high := h (lengthAt k x) ht (Nat.div_le_self ..)
    intro e
    have hu := e.2
    have hm := Nat.mul_lt_mul_of_pos_left high (show 0 < 2 * Nat.sqrt k by omega)
    have ht' := Nat.mul_le_mul_right (lengthAt k x) hr
    nlinarith only [hu, hm, ht']
  · exact h.2

theorem fault_count (hk : 2 ^ 40 ≤ k) (hn : k ^ 2 ≤ n) (ha : 0 < a) (hd : 3 ^ n ∣ a) :
    (((Ico a (18 * a)).filter (Fault k)).card : ℝ) * (n : ℝ) ^ 8 ≤ 144 * a := by
  obtain ⟨hr, h4, h8⟩ := fourth_root hk hn
  let r := Nat.sqrt k
  let t := lengthAt k a
  let b := Nat.log 2 (18 * a) + 1
  let S := (Ico a (18 * a)).filter (Fault k)
  have h0 : 8 ≤ r := by unfold r; omega
  have hrp : 0 < r := by omega
  have hn' : n ≤ Nat.log 2 a :=
    Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans (Nat.le_of_dvd ha hd))
  have tp : 1 ≤ t := by
    have hle : r ≤ n := by
      have hsr : r ^ 4 ≤ n := h4
      exact (Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) r).trans hsr
    exact (Nat.le_div_iff_mul_le hrp).mpr (by rw [one_mul]; exact hle.trans hn')
  have htr : n ≤ 2 * r * t := by
    have g : Nat.log 2 a < r * (t + 1) := Nat.lt_mul_div_succ _ hrp
    have hu := Nat.mul_le_mul_left r (show t + 1 ≤ 2 * t by omega)
    linarith
  have upper : 2 ^ b ≤ 36 * a := by
    have h := Nat.pow_log_le_self 2 (by positivity : 18 * a ≠ 0)
    unfold b
    rw [pow_succ]
    omega
  have lim : 18 * a < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) _
  have length (x : ℕ) (hx : x ∈ S) :
      t ≤ lengthAt k x ∧ lengthAt k x ≤ t + 1 ∧ lengthAt k x ≤ b := by
    obtain ⟨l, u⟩ := mem_Ico.mp (mem_filter.mp hx).1
    have tl : t ≤ lengthAt k x := Nat.div_le_div_right (Nat.log_mono_right l)
    have hb : Nat.log 2 x < b := Nat.log_lt_of_lt_pow (by omega) (u.trans lim)
    have hle : Nat.log 2 x < Nat.log 2 a + 6 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      rw [pow_add]
      have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
      rw [pow_succ] at hh
      omega
    have hdv : lengthAt k x * r ≤ Nat.log 2 x := Nat.div_mul_le_self _ _
    have g : Nat.log 2 a < r * (t + 1) := Nat.lt_mul_div_succ _ hrp
    refine ⟨tl, ?_, (Nat.div_le_self _ _).trans hb.le⟩
    by_contra! hgt
    have := Nat.mul_le_mul_right r (show t + 2 ≤ lengthAt k x by omega)
    linarith
  have cost (U : Finset ℕ) (l : ℕ) (hU : U ⊆ S) (he : ∀ x ∈ U, lengthAt k x = l) :
      (U.card : ℝ) * (n : ℝ) ^ 8 ≤ 72 * a := by
    rcases U.eq_empty_or_nonempty with h|ne
    · rw [h, card_empty, Nat.cast_zero, zero_mul]; positivity
    obtain ⟨x, hx⟩ := ne
    obtain ⟨lo, _, hi⟩ := length x (hU hx)
    rw [he x hx] at lo hi
    refine (rare_count (r := r) (t := l) (by omega)
      (htr.trans (Nat.mul_le_mul_left _ lo)) h4 (by omega) hi ?_ ?_).trans ?_
    · intro y hy
      exact mem_range.mpr ((mem_Ico.mp (mem_filter.mp (hU hy)).1).2.trans lim)
    · intro y hy
      rw [← he y hy]
      exact fault_balance h0 (lt_of_lt_of_le tp (length y (hU hy)).1) (mem_filter.mp (hU hy)).2
    · exact_mod_cast (show 2 * 2 ^ b ≤ 72 * a by omega)
  let f := fun x => lengthAt k x = t
  have p := cost (S.filter f) t (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2)
  have q := cost (S.filter (fun x => ¬f x)) (t + 1) (filter_subset _ _) (by
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    unfold f at he
    obtain ⟨u, v, _⟩ := length x hx
    omega)
  change (S.card : ℝ) * (n : ℝ) ^ 8 ≤ _
  rw [← card_filter_add_card_filter_not f, Nat.cast_add, add_mul]
  linarith only [p, q]

theorem fault_weight (hk : 2 ^ 40 ≤ k) (hn : k ^ 2 ≤ n) (ha : 0 < a) (hd : 3 ^ n ∣ a) :
    ∑ x ∈ (Ico a (18 * a)).filter (Fault k), rho n x ≤ (a : ℝ) * (2000 / (n : ℝ) ^ 2) :=
  rare_weight (by have := (fourth_root hk hn).2.2; omega) hd (filter_subset _ _)
    (fault_count hk hn ha hd)

end CollatzLocal.Power
end
