import CriticalBase
import RowArithmetic

/-!
For each smaller index, telescope the long tail and charge both orientations
of all crossing terms against the row of Q on the boundary of the square.
-/
noncomputable section
namespace Peng.Critical
open Finset

namespace Row

theorem cr_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : cr a ≤ cr b := by
  by_contra! h
  have hc := pow_lt_pow_left₀ h (cr_pos (ha.trans hab)).le (by decide : (3:ℕ) ≠ 0)
  rw [cr_cube, cr_cube] at hc
  exact not_lt.mpr (Nat.cast_le.mpr hab) hc

theorem pointwise {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    max (T a b) 0 ≤ 1/(3*cr a^2*cr b^4) * (1 - cr a/cr b) := by
  have h1 := cr_pos ha
  have h2 := cr_pos (ha.trans hab)
  have hc := cr_pos (a := a+b) (by omega)
  have hle := cr_le ha hab
  have hsub : 0 ≤ 1 - cr a/cr b := sub_nonneg.mpr ((div_le_one h2).mpr hle)
  refine max_le ?_ (by positivity)
  have cub : cr (a+b)^3 = cr a^3 + cr b^3 := by simp only [cr_cube,Nat.cast_add]
  have h := kernel_root h1.le hle cub
  unfold T K Q
  rw [← cr_cube a, ← cr_cube b]
  field_simp
  linarith only [h]

def tail (a k : ℕ) : ℝ :=
  1/(cr a^2*cr k) - 1/(2*cr a*cr (k+1)^2)

theorem tail_nonneg {a k : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) :
    0 ≤ tail a k := by
  have h1 := cr_pos ha
  have h2 := cr_pos (ha.trans hak)
  have h3 := cr_pos (a := k+1) (by omega)
  have h4 := cr_le ha (show a ≤ k+1 by omega)
  have h5 := cr_le (ha.trans hak) (show k ≤ k+1 by omega)
  unfold tail
  apply sub_nonneg.mpr
  field_simp
  calc
    _ ≤ cr (k+1) * cr (k+1) := by gcongr
    _ ≤ _ := by nlinarith

theorem step {a n : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    max (T a (n+1)) 0 ≤ tail a n - tail a (n+1) := by
  have hn := ha.trans han
  have hn' : 1 ≤ n+1 := by omega
  have hx := cr_pos ha
  have hy := cr_pos hn
  have hz := cr_pos hn'
  have ht := cr_pos (a := n+1+1) (by omega)
  have f := step_one hy (cr_le hn (Nat.le_succ n)) (by simp [cr_cube])
  have g := step_two hz (cr_le hn' (Nat.le_succ (n+1))) (by simp [cr_cube])
  refine (pointwise ha (show a ≤ n+1 by omega)).trans ?_
  unfold tail
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) (1/cr a^2)*f + (1/cr a)*g

theorem tail_sum (a k m : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) (hkm : k ≤ m) :
    ∑ b ∈ Icc (k+1) m, max (T a b) 0 ≤ tail a k := by
  suffices h : (∑ b ∈ Icc (k+1) m, max (T a b) 0) ≤ tail a k - tail a m by
    exact h.trans (sub_le_self _ (tail_nonneg ha (hak.trans hkm)))
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [show Icc (k+1) (n+1) = insert (n+1) (Icc (k+1) n) by
           ext b; simp only [mem_insert, mem_Icc]; omega,
        sum_insert (by simp)]
    linarith only [ih,step ha (hak.trans hn)]

theorem capped {a k : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) :
    tail a k + 1 / (4*cr a*cr k^2) + 3 / (50*cr a*cr k^2)
      ≤ 1 / (cr a^2*cr k) := by
  have hx := cr_pos ha
  have hz := cr_pos (ha.trans hak)
  have hy := cr_pos (a := k+1) (by omega)
  have hc : cr (k+1)^3 ≤ 2*cr k^3 := by
    simp only [cr_cube, Nat.cast_add, Nat.cast_one]
    have h : (1:ℝ) ≤ k := by exact_mod_cast ha.trans hak
    linarith
  have h2 : (cr (k+1)^2)^3 ≤ ((50/31)*cr k^2)^3 := by
    rw [← pow_mul, mul_comm 2 3, pow_mul]
    calc
      _ ≤ (2*cr k^3)^2 := by gcongr
      _ ≤ _ := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 3 2]
        gcongr
        norm_num
  have h : cr (k+1)^2 ≤ (50/31)*cr k^2 := by
    by_contra! h
    exact (not_lt.mpr h2) (pow_lt_pow_left₀ h (by positivity) (by decide))
  unfold tail
  have h' : 1 / (4*cr a*cr k^2) + 3 / (50*cr a*cr k^2) ≤ 1/(2*cr a*cr (k+1)^2) := by
    field_simp
    linarith
  linarith only [h']

theorem pay_cross (a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) :
    2 * (∑ b ∈ Icc 1 k, if a ≤ b ∧ k < a+b then max (T a b) 0 else 0)
      ≤ 1 / (4*cr a*cr k^2) := by
  let S := (Icc 1 k).filter (fun b => a ≤ b ∧ k < a+b)
  have hc : S.card ≤ a := by
    have hs : S ⊆ Icc (k+1-a) k := by
      intro b hb
      simp only [S,mem_filter,mem_Icc] at hb
      exact mem_Icc.mpr ⟨by omega, hb.1.2⟩
    refine (card_le_card hs).trans ?_
    rw [Nat.card_Icc]
    omega
  have hx := cr_pos ha
  have hz := cr_pos (ha.trans hak)
  have h : ∀ b ∈ S, 2 * max (T a b) 0 ≤ (1 / (4*cr a*cr k^2)) / a := by
    intro b hb
    simp only [S,mem_filter,mem_Icc] at hb
    have hzb : cr k^3 ≤ 2*cr b^3 := by
      rw [cr_cube, cr_cube]
      exact_mod_cast (show k ≤ 2*b by omega)
    rw [le_div_iff₀ (by positivity),← cr_cube a,mul_comm _ (cr a^3),← mul_assoc,mul_comm _ 2]
    exact (mul_le_mul_of_nonneg_left (pointwise ha hb.2.1) (by positivity)).trans
      (crossing hx (cr_le ha hb.2.1) (cr_le hb.1.1 hb.1.2) hzb)
  rw [← sum_filter, mul_sum]
  calc
    _ ≤ ∑ _ ∈ S, (1 / (4*cr a*cr k^2)) / a := sum_le_sum h
    _ = (S.card:ℝ) * ((1 / (4*cr a*cr k^2)) / a) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (a:ℝ) * ((1 / (4*cr a*cr k^2)) / a) := by gcongr
    _ = _ := by field_simp

theorem boundary (a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) :
    1 / (cr a^2*cr k) ≤ ∑ b ∈ Icc 1 k, if k < a+b then Q a b else 0 := by
  let S := (Icc 1 k).filter (fun b => k < a+b)
  have hS : S = Icc (k+1-a) k := by
    ext b
    simp only [S,mem_filter,mem_Icc]
    omega
  have hc : S.card = a := by rw [hS,Nat.card_Icc];omega
  have hx := cr_pos ha
  have hz := cr_pos (ha.trans hak)
  rw [← sum_filter]
  calc
    _ = ∑ _ ∈ S, 1 / (cr a^5 * cr k) := by
        rw [sum_const,nsmul_eq_mul,hc,← cr_cube a]
        field_simp
    _ ≤ _ := by
      apply sum_le_sum
      intro b hb
      have hb' := mem_Icc.mp (mem_filter.mp hb).1
      have hy := cr_pos hb'.1
      unfold Q
      have hr := cr_le hb'.1 hb'.2
      gcongr

end Row

theorem row_strengthened (a k m : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) (hkm : k ≤ m) :
    (∑ b ∈ Finset.Icc (k+1) m, max (T a b) 0) +
    2 * (∑ b ∈ Finset.Icc 1 k, if a ≤ b ∧ k < a+b then max (T a b) 0 else 0)
    + 3 / (50*cr a*cr k^2)
      ≤ ∑ b ∈ Finset.Icc 1 k, if k < a+b then Q a b else 0 := by
  exact (add_le_add_left (add_le_add (Row.tail_sum a k m ha hak hkm)
        (Row.pay_cross a k ha hak)) _).trans ((Row.capped ha hak).trans (Row.boundary a k ha hak))

theorem row (a k m : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) (hkm : k ≤ m) :
    (∑ b ∈ Finset.Icc (k+1) m, max (T a b) 0) +
    2 * (∑ b ∈ Finset.Icc 1 k, if a ≤ b ∧ k < a+b then max (T a b) 0 else 0)
      ≤ ∑ b ∈ Finset.Icc 1 k, if k < a+b then Q a b else 0 := by
  have h := cr_pos ha
  have z := cr_pos (ha.trans hak)
  exact (le_add_of_nonneg_right (by positivity)).trans (row_strengthened a k m ha hak hkm)

end Peng.Critical
