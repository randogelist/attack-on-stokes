import OddZeta.Uniform10r3.Spine.PowerSums
import OddZeta.Uniform10r3.Spine.Hankel

/-! Termwise bounds for the real logarithmic weight profile. -/
noncomputable section
namespace UniformOddZeta.Sampling

def profileCoeff (r t : ℕ) (m : ℝ) (n : ℕ) : ℝ :=
  ((cutoff r : ℝ) * totalPow (poleEnd t) (2 * n) - (r : ℝ) * totalPow (M t) (2 * n)) /
    ((n : ℝ) * m ^ (2 * n))

theorem totalPow_upper_sharp (a p : ℕ) :
    ((p : ℝ) + 1) * totalPow a p ≤
      (a : ℝ) ^ (p + 1) + ((p : ℝ) + 1) * (a : ℝ) ^ p := by
  cases a with
  | zero =>
    simp only [totalPow, Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero]
    positivity
  | succ a =>
    rw [totalPow_succ, Nat.cast_succ, mul_add]
    exact add_le_add (totalPow_upper a p) le_rfl

theorem profileCoeff_nonpos (r t : ℕ) (m : ℝ) (n : ℕ)
    (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t) (hm : (M t : ℝ) < m) (hn : 3 ≤ n) :
    profileCoeff r t m n ≤ 0 := by
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.cast_nonneg _) hm
  have hcut : (cutoff r : ℝ) ≤ 4 * (r : ℝ) := by
    exact_mod_cast (cutoff_spec r hr h3).2.2.2.1
  have ha : (poleEnd t : ℝ) + 1 ≤ (3 / 4 : ℝ) * (M t : ℝ) := by
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    unfold poleEnd M
    push_cast
    linarith only [ht']
  have hc : 4 * (3 / 4 : ℝ) ^ (2 * n + 1) ≤ 1 := by
    have hp : (3 / 4 : ℝ) ^ (2 * n + 1) ≤ (3 / 4 : ℝ) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 4)).trans (by norm_num)
  have hpow : (cutoff r : ℝ) * ((poleEnd t : ℝ) + 1) ^ (2 * n + 1) ≤
      (r : ℝ) * (M t : ℝ) ^ (2 * n + 1) := by
    calc
      _ ≤ (4 * (r : ℝ)) * ((3 / 4 : ℝ) * (M t : ℝ)) ^ (2 * n + 1) :=
        mul_le_mul hcut (pow_le_pow_left₀ (by positivity) ha _) (by positivity) (by positivity)
      _ = (4 * (3 / 4 : ℝ) ^ (2 * n + 1)) * ((r : ℝ) * (M t : ℝ) ^ (2 * n + 1)) := by
        rw [mul_pow]
        ring
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc
          (by positivity : 0 ≤ (r : ℝ) * (M t : ℝ) ^ (2 * n + 1))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold profileCoeff
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) * m ^ (2 * n)), zero_mul]
  apply sub_nonpos.mpr
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (↑(2 * n : ℕ) : ℝ) + 1 by positivity)
  linear_combination (cutoff r : ℝ) * totalPow_upper (poleEnd t) (2 * n) +
    hpow + (r : ℝ) * totalPow_lower (M t) (2 * n)

private theorem quotient_profile (a b x y q r p w : ℝ) (hp : 0 < p) (hw : 0 < w)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (ha : p * a ≤ x + p * w) (hb : y ≤ p * b) :
    (q * a - r * b) / w ≤ (q * x - r * y) / (p * w) + q := by
  have h : p * (q * a - r * b) ≤ q * x - r * y + q * (p * w) := by
    linear_combination q * ha + r * hb
  calc
    _ = p * (q * a - r * b) / (p * w) := (mul_div_mul_left _ _ hp.ne').symm
    _ ≤ (q * x - r * y + q * (p * w)) / (p * w) :=
      div_le_div_of_nonneg_right h (mul_pos hp hw).le
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ (mul_pos hp hw).ne']

theorem profileCoeff_upper (r t : ℕ) (m : ℝ) (n : ℕ)
    (hm : (M t : ℝ) < m) (hn : 1 ≤ n) :
    profileCoeff r t m n ≤
      ((cutoff r : ℝ) * (poleEnd t : ℝ) ^ (2 * n + 1) -
        (r : ℝ) * (M t : ℝ) ^ (2 * n + 1)) /
        ((n : ℝ) * ((2 : ℝ) * n + 1) * m ^ (2 * n)) + (cutoff r : ℝ) := by
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.cast_nonneg _) hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have ham : (poleEnd t : ℝ) ≤ m := by
    refine le_trans ?_ hm.le
    exact_mod_cast (show poleEnd t ≤ M t by unfold poleEnd M; omega)
  have he : (poleEnd t : ℝ) ^ (2 * n) ≤ (n : ℝ) * m ^ (2 * n) :=
    (pow_le_pow_left₀ (by positivity) ham _).trans (le_mul_of_one_le_left (by positivity) hn')
  have ha := totalPow_upper_sharp (poleEnd t) (2 * n)
  have hb := totalPow_lower (M t) (2 * n)
  have hcast : (↑(2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast] at ha hb
  unfold profileCoeff
  rw [show (n : ℝ) * ((2 : ℝ) * n + 1) * m ^ (2 * n) =
      (2 * (n : ℝ) + 1) * ((n : ℝ) * m ^ (2 * n)) by ring]
  refine quotient_profile (totalPow (poleEnd t) (2 * n)) (totalPow (M t) (2 * n))
    ((poleEnd t : ℝ) ^ (2 * n + 1)) ((M t : ℝ) ^ (2 * n + 1))
    (cutoff r : ℝ) (r : ℝ) (2 * (n : ℝ) + 1) ((n : ℝ) * m ^ (2 * n))
    (by positivity) (by positivity) (by positivity) (by positivity) ?_ hb
  exact ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity)))

end UniformOddZeta.Sampling
