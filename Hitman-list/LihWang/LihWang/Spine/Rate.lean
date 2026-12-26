import LihWang.Spine.Bounds

/-! Quadratic cutoff, §3. Multiply the geometric rate by its denominator
throughout, so the comparison applies directly to the weighted estimate. -/

namespace LihWang

/-- A dimension bound and a scalar square comparison imply the rate bound. -/
theorem rate_bound {n r m q : ℝ} (hr : 2 ≤ r) (hm : 16 ≤ m)
    (hn : m * r^2 ≤ n) (hq : 0 ≤ q) (hc : 2 * (15/8 : ℝ)^2 ≤ q^2 * m) :
    (15/8 : ℝ) * (r-1) * Real.sqrt (2*n) ≤ q * (n-r+1) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 ≤ r - 1 := by linarith
  have hnr : r ^ 2 ≤ n := by
    nlinarith only [hn, sq_nonneg r, mul_le_mul_of_nonneg_right hm (sq_nonneg r)]
  have hn0 : 0 ≤ n := (sq_nonneg r).trans hnr
  have hsize : (15/8 : ℝ) * r * Real.sqrt (2*n) ≤ q * n := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hq hn0)
    calc
      ((15/8 : ℝ) * r * Real.sqrt (2*n)) ^ 2 =
          2 * (15/8 : ℝ)^2 * (r^2 * n) := by
        rw [mul_pow, Real.sq_sqrt (show 0 ≤ 2*n by positivity)]
        ring
      _ ≤ q^2 * m * (r^2 * n) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg r) hn0)
      _ = q^2 * n * (m * r^2) := by ring
      _ ≤ q^2 * n * n := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = (q * n)^2 := by ring
  have hscale : n * (r - 1) ≤ r * (n - r + 1) := by
    nlinarith only [hnr, hr0]
  refine le_of_mul_le_mul_left ?_ hr0
  calc
    r * ((15/8 : ℝ) * (r-1) * Real.sqrt (2*n)) =
        (15/8 : ℝ) * r * Real.sqrt (2*n) * (r-1) := by ring
    _ ≤ q * n * (r-1) := mul_le_mul_of_nonneg_right hsize hr1
    _ = q * (n * (r-1)) := by ring
    _ ≤ q * (r * (n-r+1)) := mul_le_mul_of_nonneg_left hscale hq
    _ = r * (q * (n-r+1)) := by ring

/-- Equation (9), after replacing the final k−2 falling-factorial factors
by their common lower bound. Here a is the quadratic coefficient. -/
theorem weighted_to_geometric {n r q a b : ℝ} {k : ℕ}
    (hk : 3 ≤ k) (hkr : (k : ℝ) ≤ r) (hn : 16*r^2 ≤ n) (ha : 0 ≤ a)
    (hrate : (15/8 : ℝ) * (r-1) * Real.sqrt (2*n) ≤ q * (n-r+1))
    (hw : |b| * ((k.factorial : ℝ) * n * (n-r+1)^(k-2)) ≤
      a * (r-1)^(k-2) * (derangementWeight r k * derangementWeight (2*n/r) k)) :
    |b| ≤ (13/40 : ℝ) * a * q^(k-2) := by
  have hr : 3 ≤ r := (show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk).trans hkr
  have hr1 : 0 ≤ r - 1 := by linarith
  have hn0 : 0 < n := by nlinarith only [hn, hr, sq_nonneg (r - 1)]
  have hd : 0 < n - r + 1 := by nlinarith only [hn, hr, sq_nonneg (r - 1)]
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hsqrt : Real.sqrt (2*n)^k = 2*n * Real.sqrt (2*n)^(k-2) := by
    calc
      Real.sqrt (2*n)^k = Real.sqrt (2*n)^(2+(k-2)) := by
        rw [show 2 + (k - 2) = k by omega]
      _ = _ := by rw [pow_add, Real.sq_sqrt (show 0 ≤ 2*n by positivity)]
  have hpow := pow_le_pow_left₀
    (show 0 ≤ (15/8 : ℝ) * (r-1) * Real.sqrt (2*n) by positivity) hrate (k-2)
  have hweights := mul_le_mul_of_nonneg_left (derangementWeight_product_le hk hkr hn)
    (show 0 ≤ a * (r-1)^(k-2) by positivity)
  refine le_of_mul_le_mul_right ?_
    (show 0 < (k.factorial : ℝ) * n * (n-r+1)^(k-2) by positivity)
  refine (hw.trans hweights).trans ?_
  calc
    _ = ((13/40 : ℝ) * a * ((k.factorial : ℝ) * n)) *
          ((15/8 : ℝ) * (r-1) * Real.sqrt (2*n))^(k-2) := by
      rw [hsqrt, mul_pow ((15/8 : ℝ) * (r-1)), mul_pow (15/8 : ℝ)]
      ring
    _ ≤ ((13/40 : ℝ) * a * ((k.factorial : ℝ) * n)) *
          (q * (n-r+1))^(k-2) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [mul_pow q]; ring

end LihWang
