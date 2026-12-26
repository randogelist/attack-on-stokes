import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic cutoff, §3. Squaring the normalized bounds lets the induction
use rational constants. The cycle enumerator is represented by (7). -/
namespace LihWang

noncomputable section

/-- Derangement cycle weight in its recurrence presentation. -/
def derangementWeight (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k + 2 => ((k + 1 : ℕ) : ℝ) *
      (derangementWeight s (k + 1) + s * derangementWeight s k)

theorem derangementWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    0 ≤ derangementWeight s k := by
  induction k using Nat.twoStepInduction
  · simp [derangementWeight]
  · simp [derangementWeight]
  · rename_i k ih₀ ih₁
    rw [derangementWeight]
    exact mul_nonneg (by positivity) (add_nonneg ih₁ (mul_nonneg hs ih₀))

/-- The squared majorant at degree j + 3. Here d = c² and
C is one half the square of the bound for R. -/
private def majorant (s d C : ℝ) (j : ℕ) : ℝ :=
  C * ((j + 3).factorial : ℝ) * s ^ (j + 3) * d ^ (j + 1)

private theorem majorant_succ (s d C : ℝ) (j : ℕ) :
    majorant s d C (j + 1) = ((j + 4 : ℕ) : ℝ) * s * d * majorant s d C j := by
  unfold majorant
  rw [show j + 1 + 3 = (j + 3) + 1 by omega, Nat.factorial_succ,
      pow_succ s (j + 3), pow_succ d (j + 1)]
  push_cast
  ring

private theorem weight_step {m s d u v a b F G : ℝ}
    (hm : 0 ≤ m) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hYoung : ∀ x y : ℝ, (x + y) ^ 2 ≤ u * x ^ 2 + v * y ^ 2)
    (hdom : u * d * m + v * s ≤ d ^ 2 * s)
    (hF : F = m * s * d * G) (ha : a ^ 2 ≤ F) (hb : b ^ 2 ≤ G) :
    (m * (a + s * b)) ^ 2 ≤ (m + 1) * s * d * F := by
  have hG0 := (sq_nonneg b).trans hb
  have hF0 := (sq_nonneg a).trans ha
  calc
    _ ≤ m ^ 2 * (u * F + v * (s ^ 2 * G)) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg m)
      refine (hYoung a (s * b)).trans ?_
      rw [mul_pow]
      exact add_le_add (mul_le_mul_of_nonneg_left ha hu)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (sq_nonneg s)) hv)
    _ ≤ m * s * d * F := by
      rw [hF]
      calc
        _ = (m ^ 2 * s * G) * (u * d * m + v * s) := by ring
        _ ≤ (m ^ 2 * s * G) * (d ^ 2 * s) :=
          mul_le_mul_of_nonneg_left hdom (by positivity)
        _ = _ := by ring
    _ ≤ (m + 1) * s * d * F := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show m ≤ m + 1 by linarith) hs) hd) hF0

private theorem squared_majorant {s d C L u v : ℝ}
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hL : 0 ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hYoung : ∀ x y : ℝ, (x + y) ^ 2 ≤ u * x ^ 2 + v * y ^ 2)
    (hdom : ∀ m : ℝ, 0 ≤ m → L * m ≤ s → u * d * m + v * s ≤ d ^ 2 * s)
    (base₃ : L * 3 ≤ s → 4 ≤ C * 6 * s * d)
    (base₄ : L * 4 ≤ s → (6 + 3 * s) ^ 2 ≤ C * 24 * s ^ 2 * d ^ 2)
    (j : ℕ) (hj : L * ((j + 3 : ℕ) : ℝ) ≤ s) :
    derangementWeight s (j + 3) ^ 2 ≤ majorant s d C j := by
  induction j using Nat.twoStepInduction
  · have hb := base₃ (by norm_num at hj ⊢; exact hj)
    have h₃ : derangementWeight s 3 = 2 * s := by
      norm_num [derangementWeight] <;> ring
    change derangementWeight s 3 ^ 2 ≤ C * ((3 : ℕ).factorial : ℝ) * s ^ 3 * d ^ 1
    rw [h₃, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial]]
    calc
      _ = s ^ 2 * 4 := by ring
      _ ≤ s ^ 2 * (C * 6 * s * d) := mul_le_mul_of_nonneg_left hb (sq_nonneg s)
      _ = _ := by ring
  · have hb := base₄ (by norm_num at hj ⊢; exact hj)
    have h₄ : derangementWeight s 4 = s * (6 + 3 * s) := by
      norm_num [derangementWeight] <;> ring
    change derangementWeight s 4 ^ 2 ≤ C * ((4 : ℕ).factorial : ℝ) * s ^ 4 * d ^ 2
    rw [h₄, show ((4 : ℕ).factorial : ℝ) = 24 by norm_num [Nat.factorial]]
    calc
      _ = s ^ 2 * (6 + 3 * s) ^ 2 := by rw [mul_pow]
      _ ≤ s ^ 2 * (C * 24 * s ^ 2 * d ^ 2) := mul_le_mul_of_nonneg_left hb (sq_nonneg s)
      _ = _ := by ring
  · rename_i j ih₀ ih₁
    have hm : L * ((j + 4 : ℕ) : ℝ) ≤ s := by
      push_cast at hj ⊢
      linarith
    have hp : L * ((j + 3 : ℕ) : ℝ) ≤ s := by
      push_cast at hm ⊢
      linarith
    have ha := ih₁ (show L * ((j + 1 + 3 : ℕ) : ℝ) ≤ s from hm)
    have hb := ih₀ hp
    have hstep := weight_step (m := ((j + 4 : ℕ) : ℝ)) (by positivity) hs hd hu hv
      hYoung (hdom _ (by positivity) hm) (majorant_succ s d C j) ha hb
    rw [derangementWeight, majorant_succ s d C (j + 1)]
    rw [show ((j + 1 + 4 : ℕ) : ℝ) = ((j + 4 : ℕ) : ℝ) + 1 by push_cast; ring]
    exact hstep

/-- The row bound, in squared form. -/
theorem derangementWeight_row_sq {r : ℝ} {k : ℕ} (hk : 3 ≤ k)
    (hkr : (k : ℝ) ≤ r) :
    derangementWeight r k ^ 2 ≤
      ((81 / 50 : ℝ) ^ 2 / 24) * (k.factorial : ℝ) * r ^ k *
        ((5 / 3 : ℝ) ^ 2) ^ (k - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have hr : 0 ≤ r := (Nat.cast_nonneg _).trans hkr
  change derangementWeight r (j + 3) ^ 2 ≤
    majorant r ((5 / 3) ^ 2) ((81 / 50) ^ 2 / 24) j
  refine squared_majorant (d := (5/3)^2) (C := (81/50)^2 / 24)
    (L := 1) (u := 5/3) (v := 5/2)
    hr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ j (by simpa only [one_mul] using hkr)
  · intro x y
    nlinarith only [sq_nonneg (2 * x - 3 * y)]
  · intro m hm hms
    linarith
  · intro h
    linarith
  · intro h
    nlinarith only [h, sq_nonneg (r - 4)]

/-- The column bound, in squared form. -/
theorem derangementWeight_col_sq {s : ℝ} {k : ℕ} (hk : 3 ≤ k)
    (hks : 32 * (k : ℝ) ≤ s) :
    derangementWeight s k ^ 2 ≤
      ((195 / 81 : ℝ) ^ 2 / 24) * (k.factorial : ℝ) * s ^ k *
        ((9 / 8 : ℝ) ^ 2) ^ (k - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have hs : 0 ≤ s := (show (0 : ℝ) ≤ 32 * ((j + 3 : ℕ) : ℝ) by positivity).trans hks
  change derangementWeight s (j + 3) ^ 2 ≤
    majorant s ((9 / 8) ^ 2) ((195 / 81) ^ 2 / 24) j
  refine squared_majorant (d := (9/8)^2) (C := (195/81)^2 / 24)
    (L := 32) (u := 6) (v := 6/5)
    hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ j hks
  · intro x y
    nlinarith only [sq_nonneg (5 * x - y)]
  · intro m hm hms
    linarith
  · intro h
    linarith
  · intro h
    nlinarith only [h, sq_nonneg (s - 128)]

/-- Equation (8) of the sparse permanent bound. -/
theorem derangementWeight_product_le {n r : ℝ} {k : ℕ}
    (hk : 3 ≤ k) (hkr : (k : ℝ) ≤ r) (hn : 16 * r ^ 2 ≤ n) :
    derangementWeight r k * derangementWeight (2 * n / r) k ≤
      (13 / 40 : ℝ) * ((k.factorial : ℝ) / 2) * Real.sqrt (2 * n) ^ k *
        (15 / 8 : ℝ) ^ (k - 2) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr := hk0.trans_le hkr
  have hn0 : 0 ≤ 2 * n := by nlinarith [sq_nonneg r]
  have hks : 32 * (k : ℝ) ≤ 2 * n / r := by
    apply (le_div_iff₀ hr).2
    nlinarith only [hn, mul_le_mul_of_nonneg_right hkr hr.le]
  have hprod := mul_le_mul (derangementWeight_row_sq hk hkr)
    (derangementWeight_col_sq hk hks) (sq_nonneg _)
    ((sq_nonneg _).trans (derangementWeight_row_sq hk hkr))
  have hrs : r ^ k * (2 * n / r) ^ k = (Real.sqrt (2 * n) ^ k) ^ 2 := by
    rw [← mul_pow, mul_comm r (2 * n / r), div_mul_cancel₀ _ hr.ne', ← pow_mul, Nat.mul_comm k 2,
      pow_mul, Real.sq_sqrt hn0]
  have hc : ((5 / 3 : ℝ) ^ 2) ^ (k - 2) * ((9 / 8 : ℝ) ^ 2) ^ (k - 2) =
      ((15 / 8 : ℝ) ^ (k - 2)) ^ 2 := by
    rw [← mul_pow, ← mul_pow, show (5 / 3 : ℝ) * (9 / 8) = 15 / 8 by norm_num,
      ← pow_mul, ← pow_mul, Nat.mul_comm]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow (derangementWeight r k)]
  refine hprod.trans (le_of_eq ?_)
  calc
    _ = (13 / 40 : ℝ) ^ 2 * ((k.factorial : ℝ) / 2) ^ 2 *
          (r ^ k * (2 * n / r) ^ k) *
          (((5 / 3 : ℝ) ^ 2) ^ (k - 2) * ((9 / 8 : ℝ) ^ 2) ^ (k - 2)) := by ring
    _ = _ := by rw [hrs, hc]; ring

end
end LihWang
