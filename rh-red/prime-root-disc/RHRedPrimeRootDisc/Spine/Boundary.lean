import RHRedPrimeRootDisc.Spine.Pieces
import RHRedPrimeRootDisc.Spine.Series
import RHRedPrimeRootDisc.Spine.RealBounds

/-!
The cut at exp V. On the right semicircle we subtract a finite prefix
from the convergent series. On the left semicircle we use only the
finite prefix and the uniform disc bound for the analytic function.
-/

noncomputable section
namespace RHRedPrimeRootDisc
open Finset Filter

private theorem piece_right {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x y K : ℝ} {z : ℂ}
    (hx : 0 < x) (hxy : x ≤ y) (hK : 0 ≤ K) (hs : 0 < z.re) (hs1 : z.re < 1)
    (h : ∀ t ∈ Set.Icc x y, (∑ n ∈ Ioc ⌊x⌋₊ ⌊t⌋₊, a n) ≤ K * t) :
    ‖piece a x y z‖ ≤ K * (1 + z.re) / z.re * x ^ (-z.re) :=
  (piece_norm ha x y z).trans (right_sum ha hx hxy hK hs hs1 h)

private theorem piece_left {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x y K s : ℝ} {z : ℂ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) (hK : 0 ≤ K)
    (hs : 0 < s) (hs1 : s < 1) (hz : z.re = -s)
    (h : ∀ t ∈ Set.Icc x y, (∑ n ∈ Ioc ⌊x⌋₊ ⌊t⌋₊, a n) ≤ K * t) :
    ‖piece a x y z‖ ≤ K / s * y ^ s := by
  have hn := piece_norm ha x y z
  simp only [hz, sub_neg_eq_add] at hn
  exact hn.trans (left_sum ha hx hxy hy hK hs hs1 h)

private theorem piece_tail {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (h0 : a 0 = 0)
    {x K : ℝ} {z v : ℂ} (hx : 0 < x) (hK : 0 ≤ K) (hs : 0 < z.re) (hs1 : z.re < 1)
    (h : ∀ t : ℝ, x ≤ t → (∑ n ∈ Ioc ⌊x⌋₊ ⌊t⌋₊, a n) ≤ K * t)
    (hv : HasSum (fun n : ℕ => (a n : ℂ) / (n : ℂ) ^ (1 + z)) v) :
    ‖v - piece a 0 x z‖ ≤ K * (1 + z.re) / z.re * x ^ (-z.re) := by
  refine le_of_tendsto ((piece_tendsto h0 hv).sub_const (piece a 0 x z)).norm ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
  change ‖piece a 0 (n : ℝ) z - piece a 0 x z‖ ≤ _
  rw [← piece_add a hx.le hn z, add_sub_cancel_left]
  exact piece_right ha hx hn hK hs hs1 (fun t ht => h t ht.1)

private theorem restrict_sum (q : ℕ) {x y : ℝ} (h : x ≤ y) (t : ℝ) :
    (∑ n ∈ Ioc ⌊y⌋₊ ⌊t⌋₊, coeff q n) ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊t⌋₊, coeff q n := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => coeff_nonneg q n)
  intro n hn
  exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.floor_mono h) (mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2⟩

private theorem full_sum (q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ n ∈ Ioc ⌊(0 : ℝ)⌋₊ ⌊t⌋₊, coeff q n) ≤ 8 * (q : ℝ) * t := by
  rw [Nat.floor_zero]
  have hc : Real.log 4 + 4 ≤ 8 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact (coeff_upper q ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) ht)

/-- Common budget on the punctured circle. The multiplier vanishes at
the two imaginary endpoints. -/
theorem boundary (q : ℕ) {V D R : ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hD : 0 ≤ D) (hV : D ≤ V) (hR : R < 1) (hz : ‖z‖ = R)
    (hs : 0 < |z.re|) (hf : ‖F z‖ ≤ 2 * (q : ℝ))
    (hv : 0 < z.re → HasSum (fun n : ℕ => (coeff q n : ℂ) / (n : ℂ) ^ (1 + z)) (F z / z))
    (low : ∀ t ∈ Set.Icc (Real.exp (V - D)) (Real.exp (V + D)),
      (∑ n ∈ Ioc ⌊Real.exp (V - D)⌋₊ ⌊t⌋₊, coeff q n) ≤ 2 / 5 * t) :
    ‖Complex.exp ((V : ℂ) * z) * (F z - z * piece (coeff q) 0 (Real.exp V) z)‖ ≤
      R * (2 / 5 * (1 + |z.re|) / |z.re|) +
      32 * (q : ℝ) * (R / |z.re|) * Real.exp (-D * |z.re|) := by
  have hsR := (Complex.abs_re_le_norm z).trans_eq hz
  have hs1 := hsR.trans_lt hR
  have hR0 := hs.trans_le hsR
  have hx := Real.exp_pos (V - D)
  have hy := Real.exp_pos V
  have hu := Real.exp_pos (V + D)
  have hxy := Real.exp_le_exp.mpr (sub_le_self V hD)
  have hyu := Real.exp_le_exp.mpr (le_add_of_nonneg_right hD : V ≤ V + D)
  have hK : 0 ≤ 8 * (q : ℝ) := by positivity
  have hL : (0 : ℝ) ≤ 2 / 5 := by norm_num
  have ha := coeff_nonneg q
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  by_cases hp : 0 < z.re
  · rw [abs_of_pos hp] at hsR hs1 ⊢
    have hr := piece_right (z := z) ha hy hyu hL hp hs1 (fun t ht =>
      (restrict_sum q hxy t).trans (low t ⟨hxy.trans ht.1, ht.2⟩))
    have ht := piece_tail (z := z) ha (by simp [coeff]) hu hK hp hs1
      (fun t h => (restrict_sum q hu.le t).trans (full_sum q (hu.le.trans h))) (hv hp)
    have hne : z ≠ 0 := by intro he; simp [he] at hp
    have he : F z - z * piece (coeff q) 0 (Real.exp V) z =
        z * (piece (coeff q) (Real.exp V) (Real.exp (V + D)) z +
          (F z / z - piece (coeff q) 0 (Real.exp (V + D)) z)) := by
      rw [← piece_add (coeff q) hy.le hyu z, mul_add, mul_sub, mul_div_cancel₀ _ hne]
      ring
    rw [he, norm_mul, hz]
    refine le_trans ?_ (bound_right hD hV hp hsR hR (Nat.cast_nonneg q))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hr ht)) hR0.le)
      (Real.exp_pos _).le
  · have he : z.re = -|z.re| := by rw [abs_of_nonpos (le_of_not_gt hp), neg_neg]
    have hl := piece_left (z := z) ha le_rfl hx.le hx hK hs hs1 he (fun t ht => full_sum q ht.1)
    have hc := piece_left (z := z) ha hx.le hxy hy hL hs hs1 he
      (fun t ht => low t ⟨ht.1, ht.2.trans hyu⟩)
    rw [show V * z.re = V * -|z.re| from congrArg (V * ·) he, ← piece_add (coeff q) hx.le hxy z]
    refine le_trans ?_ (bound_left hD hV hs hsR hR (Nat.cast_nonneg q))
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (norm_sub_le _ _).trans (add_le_add hf ?_)
    rw [norm_mul, hz]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hl hc)) hR0.le

end RHRedPrimeRootDisc
