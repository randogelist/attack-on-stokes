import FRONTIER_PRIME.UniformChebotarev.Defs

/-!
# The averaged zero term on the critical line

On the first height interval the real part bounds the denominator.
For higher intervals the imaginary part gives the required decay.
-/

namespace FrontierPrime.UC
set_option autoImplicit false

noncomputable def kernel (v : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1,
    (((((v : ℝ) + t : ℝ) : ℂ) ^ z - (((1 : ℝ) + t : ℝ) : ℂ) ^ z) / z)

private theorem unit_integral_bound (F : ℝ → ℂ) (C : ℝ)
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖F t‖ ≤ C) :
    ‖∫ t in (0 : ℝ)..1, F t‖ ≤ C := by
  have hu : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖F t‖ ≤ C := by
    rwa [Set.uIoc_of_le zero_le_one]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hu

theorem kernel_line {v k : ℕ} (hv : 2 ≤ v) (hk : 1 ≤ k)
    {z : ℂ} (hz : z.re = (1 : ℝ) / 2) (hb : (k : ℝ) - 1 ≤ |z.im|) :
    ‖kernel v z‖ ≤ 8 * Real.sqrt (v : ℝ) / (k : ℝ) := by
  have hvR : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hden : (k : ℝ) / 2 ≤ ‖z‖ := by
    by_cases h : k = 1
    · rw [h, Nat.cast_one, ← hz]
      exact Complex.re_le_norm z
    · have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      linarith only [h2, hb, Complex.abs_im_le_norm z]
  have hpow (x : ℝ) (hx : 0 < x) (hmax : x ≤ (v : ℝ) + 1) :
      ‖(x : ℂ) ^ z‖ ≤ 2 * Real.sqrt (v : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx z, hz, ← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg v)]
    linarith only [hvR, hmax]
  unfold kernel
  refine unit_integral_bound _ _ ?_
  intro t ht
  obtain ⟨ht0, ht1⟩ := ht
  have htop := hpow ((v : ℝ) + t) (by linarith) (by linarith)
  have hbottom := hpow (1 + t) (by linarith) (by linarith)
  rw [norm_div]
  calc
    _ ≤ (2 * Real.sqrt (v : ℝ) + 2 * Real.sqrt (v : ℝ)) / ‖z‖ :=
      div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add htop hbottom))
        (norm_nonneg _)
    _ ≤ (2 * Real.sqrt (v : ℝ) + 2 * Real.sqrt (v : ℝ)) / ((k : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (half_pos hkR) hden
    _ = _ := by rw [div_div_eq_mul_div]; ring

end FrontierPrime.UC
