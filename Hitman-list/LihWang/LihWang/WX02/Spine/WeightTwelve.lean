import LihWang.WX02.Spine.Support
import Mathlib.Tactic.FieldSimp

/-! The private induction from LihWang.Spine.Bounds is specialized with
a support-dependent leading term. The native sparse files stay intact. -/

noncomputable section
namespace LihWang.WX02
namespace Cutoff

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


private theorem fourth_start {s p d L u v : ℝ} {k : ℕ}
    (hk : 4 ≤ k) (hs : 4 ≤ s) (hp : 3 ≤ p) (hps : 6 + 3*s ≤ p*s)
    (hd : 0 < d) (hd' : d ≤ 3) (hL : 0 ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hYoung : ∀ x y : ℝ, (x + y)^2 ≤ u*x^2 + v*y^2)
    (hdom : ∀ m : ℝ, 0 ≤ m → L*m ≤ s → u*d*m + v*s ≤ d^2*s)
    (hks : L * (k : ℝ) ≤ s) :
    derangementWeight s k ^ 2 ≤
      (p^2 / 24) * (k.factorial : ℝ) * s^k * d^(k-4) := by
  have hs0 : 0 ≤ s := by linarith
  have b3 : L * 3 ≤ s → 4 ≤ p^2 / (24*d^2) * 6 * s * d := by
    intro _
    have h : 54 ≤ p * (p*s) := by
      have hh := mul_le_mul hp (show 18 ≤ p*s by linarith) (by norm_num) (by linarith)
      linarith only [hh]
    rw [show p^2 / (24*d^2) * 6 * s * d = p^2*s/(4*d) by field_simp <;> ring]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [h, hd'])
  have b4 : L * 4 ≤ s → (6 + 3*s)^2 ≤ p^2 / (24*d^2) * 24 * s^2 * d^2 := by
    intro _
    rw [show p^2 / (24*d^2) * 24 * s^2 * d^2 = (p*s)^2 by field_simp <;> ring]
    exact pow_le_pow_left₀ (by linarith) hps _
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  have h := squared_majorant hs0 hd.le hL hu hv hYoung hdom b3 b4 (j+1) hks
  refine h.trans_eq ?_
  unfold majorant
  change p^2 / (24*d^2) * ((j+4).factorial : ℝ) * s^(j+4) * d^(j+2) =
    p^2 / 24 * ((j+4).factorial : ℝ) * s^(j+4) * d^j
  rw [pow_add d j 2]
  field_simp <;> ring

private theorem row {r : ℝ} {k : ℕ} (hk : 4 ≤ k) (hr : 4 ≤ r) (hkr : (k : ℝ) ≤ r) :
    derangementWeight r k ^ 2 ≤
      ((3 + 6/r)^2 / 24) * (k.factorial : ℝ) * r^k * ((13/8 : ℝ)^2)^(k-4) := by
  have hr0 : 0 < r := by linarith
  refine fourth_start (L := 1) (u := 13/8) (v := 13/5) hk hr
    (le_add_of_nonneg_right (by positivity)) ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by simpa only [one_mul] using hkr)
  · rw [add_mul, div_mul_cancel₀ _ hr0.ne']
    linarith
  · intro x y
    nlinarith only [sq_nonneg (5*x - 8*y)]
  · intro m hm hms
    linarith

private theorem col {r s : ℝ} {k : ℕ} (hk : 4 ≤ k) (hr : 4 ≤ r)
    (hrs : 24*r ≤ s) (hkr : (k : ℝ) ≤ r) :
    derangementWeight s k ^ 2 ≤
      ((3 + 1/(4*r))^2 / 24) * (k.factorial : ℝ) * s^k * ((10/9 : ℝ)^2)^(k-4) := by
  have hr0 : 0 < r := by linarith
  refine fourth_start (L := 24) (u := 11/2) (v := 11/9) hk (by linarith)
    (le_add_of_nonneg_right (by positivity)) ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by linarith)
  · rw [add_mul, div_mul_eq_mul_div, one_mul]
    have h : 6 ≤ s/(4*r) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  · intro x y
    nlinarith only [sq_nonneg (9*x - 2*y)]
  · intro m hm hms
    linarith

theorem product_bound {n r : ℝ} {k : ℕ}
    (hk : 4 ≤ k) (hr : 4 ≤ r) (hkr : (k : ℝ) ≤ r) (hn : 12*r^2 ≤ n) :
    derangementWeight r k * derangementWeight (2*n/r) k ≤
      ((3 + 6/r) * (3 + 1/(4*r)) / 24) * (k.factorial : ℝ) *
        Real.sqrt (2*n)^k * (65/36 : ℝ)^(k-4) := by
  have hr0 : 0 < r := by linarith
  have hn0 : 0 ≤ 2*n := by nlinarith only [hn, sq_nonneg r]
  have hcs : 24*r ≤ 2*n/r := (le_div_iff₀ hr0).mpr (by linarith only [hn])
  have hprod := mul_le_mul (row hk hr hkr) (col hk hr hcs hkr)
    (sq_nonneg _) ((sq_nonneg _).trans (row hk hr hkr))
  have hrs : r ^ k * (2 * n / r) ^ k = (Real.sqrt (2 * n) ^ k) ^ 2 := by
    rw [← mul_pow, mul_comm r (2 * n / r), div_mul_cancel₀ _ hr0.ne', ← pow_mul,
      Nat.mul_comm k 2, pow_mul, Real.sq_sqrt hn0]
  have hc : ((13/8 : ℝ)^2)^(k-4) * ((10/9 : ℝ)^2)^(k-4) =
      ((65/36 : ℝ)^(k-4))^2 := by
    rw [← mul_pow, ← mul_pow, show (13/8 : ℝ) * (10/9) = 65/36 by norm_num,
      ← pow_mul, ← pow_mul, Nat.mul_comm]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow (derangementWeight r k)]
  refine hprod.trans_eq ?_
  calc
    _ = ((3 + 6/r) * (3 + 1/(4*r)) / 24)^2 * (k.factorial : ℝ)^2 *
          (r^k * (2*n/r)^k) *
          (((13/8 : ℝ)^2)^(k-4) * ((10/9 : ℝ)^2)^(k-4)) := by ring
    _ = _ := by rw [hrs, hc]; ring

end Cutoff
end LihWang.WX02
end
