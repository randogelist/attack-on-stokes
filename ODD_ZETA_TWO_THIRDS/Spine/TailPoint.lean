import Spine.Interpolation
import Spine.Localization
import Spine.Kernel

/-!
# BX08. Pointwise bound beyond the interpolation nodes

The factor scale can include both the kernel at the first point and the
common denominator multiplier. All powers in the estimate are natural.
-/

namespace OddZetaTwoThirds

private theorem residual_decay {a z : ℝ} {N d e : ℕ}
    (ha : 0 < a) (haz : a ≤ z) (hdeg : d + e ≤ N / 4) :
    1 / (z / a) ^ (N / 2) * (z / a) ^ d * (z / a) ^ e ≤ (a / z) ^ (N / 4) := by
  have hr : 1 ≤ z / a := (one_le_div₀ ha).mpr haz
  have hp : 0 < z / a := zero_lt_one.trans_le hr
  have hd : d + e + N / 4 ≤ N / 2 := by omega
  rw [mul_assoc, ← pow_add, div_mul_eq_mul_div, one_mul, ← one_div_div z a, one_div_pow]
  apply (div_le_div_iff₀ (pow_pos hp (N / 2)) (pow_pos hp (N / 4))).mpr
  rw [← pow_add, one_mul]
  exact pow_le_pow_right₀ hr hd

private theorem combine_tail_factors {a z scale R H U E : ℝ} {N d e M : ℕ}
    (ha : 0 < a) (haz : a ≤ z) (hscale : 0 ≤ scale)
    (hr : 0 ≤ R) (hR : R ≤ 1 / (z / a) ^ (N / 2))
    (hH : |H| ≤ Real.exp (43000 * E) * (z / a) ^ d)
    (hU : |U| ≤ Real.exp (13 * E) * (1 / 4) ^ M * (z / a) ^ e)
    (hdeg : d + e ≤ N / 4) :
    |scale * R * H * U| ≤ scale * Real.exp (43013 * E) * ((4 : ℝ)⁻¹) ^ M * (a / z) ^ (N / 4) := by
  have h₁ := mul_le_mul_of_nonneg_left hR hscale
  have hp : 0 ≤ scale * R := mul_nonneg hscale hr
  have h₂ := mul_le_mul h₁ hH (abs_nonneg H) (hp.trans h₁)
  have h₃ := mul_le_mul h₂ hU (abs_nonneg U) ((mul_nonneg hp (abs_nonneg H)).trans h₂)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hscale, abs_of_nonneg hr]
  refine h₃.trans ?_
  calc
    _ = scale * Real.exp (43013 * E) * ((4 : ℝ)⁻¹) ^ M *
        (1 / (z / a) ^ (N / 2) * (z / a) ^ d * (z / a) ^ e) := by
      rw [show 43013 * E = 43000 * E + 13 * E by ring, Real.exp_add, one_div (4 : ℝ)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (residual_decay ha haz hdeg) (by positivity)

/-- The translated numerator estimate [U′] and the degree budget combine
with [D], [K] and [R] for every z at or beyond a + δ. -/
theorem bx08_tail_point {r n s D J m M : ℕ} {u : ℕ → ℝ} {a z δ E H scale : ℝ}
    (hr : 0 < r) (hn : 0 < n) (hδ : 0 < δ)
    (hE : E = (r : ℝ) ^ 2 * (n : ℝ) * δ)
    (ha : 10 ≤ a) (ha' : a ≤ 11) (hz : a + δ ≤ z)
    (hspace : ∀ j < J, ((j : ℝ) + 1) / (16 * (r : ℝ)) ^ 2 ≤ u j - (n : ℝ) * a)
    (hupper : ∀ j < J, u j ≤ (n : ℝ) * (a + δ))
    (hm : 40000 ≤ (m : ℝ) ^ 2 * δ) (hJM : J ≤ M)
    (hH : |H| ≤ Real.exp (43000 * E) * (z / a) ^ ((D + 1) * n))
    (hdeg : (D + 1) * n + 2 * m * M ≤ s * n / 4) (hscale : 0 ≤ scale) :
    |scale * (Kernel.R n s (Kernel.shift n z) / Kernel.R n s (Kernel.shift n a)) * H *
      Interpolation.P J u ((n : ℝ) * a) ((n : ℝ) * z) *
      Localization.B m (Localization.argument a z) ^ M| ≤
      scale * Real.exp (43013 * E) * ((4 : ℝ)⁻¹) ^ M * (a / z) ^ (s * n / 4) := by
  have ha₀ : 0 < a := by linarith only [ha]
  have haz : a < z := by linarith only [hz, hδ]
  have hv : δ ≤ z ^ 2 - a ^ 2 := by
    have hsum : 0 ≤ z + a - 1 := by linarith only [ha, haz]
    nlinarith only [hz, mul_nonneg (sub_nonneg.mpr haz.le) hsum]
  have hP := Interpolation.exp_bound_of_spacing
    (show 0 < (r : ℝ) from Nat.cast_pos.mpr hr) (show 0 < (n : ℝ) from Nat.cast_pos.mpr hn)
    hδ hE ha hz hspace hupper
  have hU := Localization.test_bound ha₀ ha' haz hm hδ hv hJM (Real.exp_pos _).le hP
  have hR := Kernel.ratio_bound s hn ha haz.le
  have hR₀ := div_pos (Kernel.R_pos n s (Kernel.shift_pos hn (ha.trans haz.le)))
    (Kernel.R_pos n s (Kernel.shift_pos hn ha))
  rw [mul_assoc]
  exact combine_tail_factors (N := s * n) ha₀ haz.le hscale hR₀.le hR hH hU hdeg

end OddZetaTwoThirds
