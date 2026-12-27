import LihWang.WX02.Spine.WeightTwelve

/-! Start the geometric tail at degree four and retain (r−1)/r twice. -/

namespace LihWang.WX02
open Finset
namespace Cutoff

private theorem compensation {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    (1+2*x) * (1+x/12) * (1-9*x/10)^2 ≤ 51/50 := by
  have h₃ := mul_le_mul_of_nonneg_right hx' (sq_nonneg x)
  have h₄ := mul_le_mul_of_nonneg_right hx' (show 0 ≤ x^3 by positivity)
  have h : (1+2*x) * (1+x/12) * (1-9*x/10)^2 ≤ 1 + 17*x/60 - 2*x^2 := by
    linarith only [h₃, h₄, sq_nonneg x]
  linarith only [h, sq_nonneg (x-17/240)]

private theorem rate {n r : ℝ} (hr : 4 ≤ r) (hn : 12*r^2 ≤ n) :
    ∃ z : ℝ, 0 ≤ z ∧ (r-1) * Real.sqrt (2*n) ≤ z * (n-r+1) ∧
      (3+6/r)*(3+1/(4*r))/12 * z^2 ≤ 51/400 ∧ (65/36)*z ≤ 37/50 := by
  have hr0 : 0 < r := by linarith
  have hn0 : 0 < n := by nlinarith only [hn, hr, sq_nonneg (r-1)]
  have hx : 1/r ≤ 1/4 := (div_le_iff₀ hr0).mpr (by linarith)
  have hx0 : 0 ≤ 1/r := by positivity
  let z := (1-9*(1/r)/10) * Real.sqrt (1/6)
  have hu : 0 ≤ 1-9*(1/r)/10 := by linarith
  have hb : (Real.sqrt (1/6 : ℝ))^2 = 1/6 := Real.sq_sqrt (by norm_num)
  refine ⟨z, mul_nonneg hu (Real.sqrt_nonneg _), ?_, ?_, ?_⟩
  · have hs : r * Real.sqrt (2*n) ≤ Real.sqrt (1/6) * n := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, hb, Real.sq_sqrt (show 0 ≤ 2*n by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hn hn0.le]
    have hscale : n*(r-1) ≤ (r-9/10)*(n-r+1) := by
      linarith only [hn, hr, sq_nonneg r]
    refine le_of_mul_le_mul_left ?_ hr0
    calc
      _ = r * Real.sqrt (2*n) * (r-1) := by ring
      _ ≤ Real.sqrt (1/6) * n * (r-1) :=
        mul_le_mul_of_nonneg_right hs (by linarith)
      _ = Real.sqrt (1/6) * (n*(r-1)) := by ring
      _ ≤ Real.sqrt (1/6) * ((r-9/10)*(n-r+1)) :=
        mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg _)
      _ = r * (z * (n-r+1)) := by unfold z; field_simp <;> ring
  · unfold z
    rw [mul_pow, hb, show 3+6/r = 3*(1+2*(1/r)) by ring,
      show 3+1/(4*r) = 3*(1+(1/r)/12) by field_simp <;> ring]
    linarith only [compensation hx0 hx]
  · have hz : z ≤ Real.sqrt (1/6) :=
      mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith)
    have ht : Real.sqrt (1/6 : ℝ) ≤ 409/1000 :=
      le_of_sq_le_sq (by rw [hb]; norm_num) (by norm_num)
    linarith only [hz, ht]

set_option maxHeartbeats 600000 in
private theorem weighted {n r a b : ℝ} {k : ℕ} (hk : 4 ≤ k)
    (hr : 4 ≤ r) (hkr : (k : ℝ) ≤ r) (hn : 12*r^2 ≤ n) (ha : 0 ≤ a)
    (hw : |b| * ((k.factorial : ℝ) * n * (n-r+1)^(k-2)) ≤
      a * (r-1)^(k-2) * (derangementWeight r k * derangementWeight (2*n/r) k)) :
    |b| ≤ 51/400 * a * (37/50)^(k-4) := by
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := rate hr hn
  have hn0 : 0 < n := by nlinarith only [hn, hr, sq_nonneg (r-1)]
  have hr0 : 0 < r := by linarith
  have hr1 : 0 ≤ r-1 := by linarith
  have hd : 0 < n-r+1 := by nlinarith only [hn, hr, sq_nonneg (r-1)]
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hsqrt : Real.sqrt (2*n)^k = 2*n * Real.sqrt (2*n)^(k-2) := by
    calc
      _ = Real.sqrt (2*n)^(2+(k-2)) := by rw [show 2 + (k-2) = k by omega]
      _ = _ := by rw [pow_add, Real.sq_sqrt (show 0 ≤ 2*n by positivity)]
  have hpow := pow_le_pow_left₀ (show 0 ≤ (r-1) * Real.sqrt (2*n) by positivity) h₁ (k-2)
  have hq := pow_le_pow_left₀ (show 0 ≤ (65/36)*z by positivity) h₃ (k-4)
  have hw' := mul_le_mul_of_nonneg_left (product_bound hk hr hkr hn)
    (show 0 ≤ a * (r-1)^(k-2) by positivity)
  have hg := mul_le_mul h₂ hq (by positivity) (by norm_num)
  have he : z^(k-2) = z^2 * z^(k-4) := by
    rw [← pow_add, show 2 + (k-4) = k-2 by omega]
  refine le_of_mul_le_mul_right ?_ (show 0 < (k.factorial : ℝ)*n*(n-r+1)^(k-2) by positivity)
  refine (hw.trans hw').trans ?_
  calc
    _ = (a * ((3+6/r)*(3+1/(4*r))/12) * (k.factorial : ℝ) * n * (65/36)^(k-4)) *
        ((r-1)*Real.sqrt (2*n))^(k-2) := by
          rw [hsqrt, mul_pow (r-1)]
          ring
    _ ≤ (a * ((3+6/r)*(3+1/(4*r))/12) * (k.factorial : ℝ) * n * (65/36)^(k-4)) *
        (z * (n-r+1))^(k-2) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((3+6/r)*(3+1/(4*r))/12 * z^2 * ((65/36)*z)^(k-4)) *
        (a * ((k.factorial : ℝ)*n*(n-r+1)^(k-2))) := by
          rw [mul_pow z, he, mul_pow (65/36 : ℝ)]
          ring
    _ ≤ (51/400 * (37/50)^(k-4)) * (a * ((k.factorial : ℝ)*n*(n-r+1)^(k-2))) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by ring

private theorem geometric_sum (n : ℕ) :
    (∑ j ∈ range n, (37/50 : ℝ)^j) ≤ 50/13 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [sum_range_succ']
      simp only [pow_succ, ← sum_mul, pow_zero]
      linarith only [ih]

private theorem lower {a : ℕ → ℝ} {t : ℝ} (n : ℕ) (ha : 0 ≤ a 2)
    (hc : -4 * a 2 ≤ 570 * a 3)
    (hg : ∀ j : ℕ, |a (j+4)| ≤ 51/400 * a 2 * (37/50) ^ j)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) : a 2 / 125 ≤ bracket a n t := by
  have he : -(∑ j ∈ range n, w (j+2) t * a (j+4)) ≤ 51/200 * a 2 * (50/13) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric_sum n) (by positivity))
    rw [← sum_neg_distrib, mul_sum]
    refine sum_le_sum ?_
    intro j _
    have hw : |w (j+2) t| ≤ 2 := by
      rw [abs_of_nonneg (w_nonneg _ ht)]
      exact w_half _ ht ht'
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul hw (hg j) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hc' : -(a 2 / 95) ≤ (1+t) * a 3 := by
    have hu := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1+t by positivity)
    linarith only [hu, mul_le_mul_of_nonneg_right ht' ha]
  unfold bracket
  rw [sum_range_succ']
  change a 2 / 125 ≤ a 2 +
    ((∑ j ∈ range n, w (j+2) t * a (j+4)) + w 1 t * a 3)
  rw [w_one]
  linarith only [ha, he, hc']

variable {r n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

theorem twelve_margin (hA : DS A) (hs : RowSupport A r) (hr : 4 ≤ r)
    (hn : 12*r^2 ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    scale A * t * (1-t) / 250 ≤ (1-t) * d n + t * A.permanent - line A t := by
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : 12*(r : ℝ)^2 ≤ n := by exact_mod_cast hn
  have hn192 : 192 ≤ (n : ℝ) := by nlinarith only [hn', hr', sq_nonneg ((r : ℝ)-4)]
  have hrn : r ≤ n := by nlinarith
  obtain ⟨ha,hq⟩ := quadratic_of_two (by omega) hA
  have hg : ∀ j : ℕ, |coeff A (j+4)| ≤ 51/400 * coeff A 2 * (37/50) ^ j := by
    intro j
    by_cases hk : j+4 ≤ r
    · have hkr : ((j+4 : ℕ) : ℝ) ≤ r := by exact_mod_cast hk
      exact weighted (k := j+4) (by omega) hr' hkr hn' ha (cycle_weighted hA hs hrn _ (by omega) hk)
    · rw [coeff_vanish hs (lt_of_not_ge hk), abs_zero]
      positivity
  have hc := cubic_at_cutoff hA (by omega) (by norm_num : (2 : ℝ) < 192) hn192
  rw [show (3 : ℝ)*(192-2) = 570 by norm_num] at hc
  have hb := lower n ha hc hg ht ht'
  have hu : 0 ≤ t * (1-t) := mul_nonneg ht (by linarith)
  rw [d, gap_identity]
  exact le_trans (le_of_eq (show scale A*t*(1-t)/250 = t*(1-t)*(scale A/250) by ring))
    (mul_le_mul_of_nonneg_left (by linarith only [hq,hb]) hu)

theorem twelve_rows (hA : DS A) (hs : RowSupport A r) (hr : 4 ≤ r)
    (hn : 12*r^2 ≤ n) : HalfChord A := by
  intro t ht ht'
  have hu : 0 ≤ 1 - t := by linarith
  have h := scale_nonneg A
  exact sub_nonneg.mp (le_trans (by positivity) (twelve_margin hA hs hr hn ht ht'))

end Cutoff

theorem twelve_active {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hA : DS A) (hs : RowSupport A r ∨ RowSupport A.transpose r)
    (hd : 12*r^2 ≤ n) : HalfChord A := by
  by_cases hr : 4 ≤ r
  · rcases hs with h | h
    · exact Cutoff.twelve_rows hA h hr hd
    · exact transpose_half (Cutoff.twelve_rows (ds_transpose hA) h hr hd)
  have h3 : ∀ B : Matrix (Fin n) (Fin n) ℝ, RowSupport B r → RowSupport B 3 := by
    rintro B ⟨I, hi, ho⟩
    exact ⟨I, by omega, ho⟩
  exact three_active hn hA (hs.imp (h3 _) (h3 _))

end LihWang.WX02
