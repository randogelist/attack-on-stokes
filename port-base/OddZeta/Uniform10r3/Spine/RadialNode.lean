import OddZeta.Uniform10r3.Spine.RadialBound

/-! Uniform bounds for reciprocal nodes on the Cauchy circles. -/
noncomputable section
namespace UniformOddZeta.Fourier

theorem radial_node (M m : ℝ) (u : ℂ) (hM : 4 ≤ M) (hm : M + 1 ≤ m)
    (hu : ‖u‖ ≤ (M⁻¹) ^ 3) :
    ‖((M : ℂ) / ((m : ℂ) + u)) ^ 2 - (↑((M / m) ^ 2 : ℝ) : ℂ)‖ ≤ 2 / M ^ 4 ∧
      ‖(M : ℂ) / ((m : ℂ) + u)‖ ≤ 1 := by
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := by linarith
  have hMm : M ≤ m := by linarith
  have hMnorm : ‖(M : ℂ)‖ = M := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM0]
  have hmnorm : ‖(m : ℂ)‖ = m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0]
  have hu1 : ‖u‖ ≤ 1 := by
    refine hu.trans ?_
    rw [inv_pow, inv_eq_one_div, div_le_iff₀ (by positivity : 0 < M ^ 3), one_mul]
    have hM1 : 1 ≤ M := by linarith
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hM1 3
  have hz : M ≤ ‖(m : ℂ) + u‖ := by
    have ht := norm_sub_le ((m : ℂ) + u) u
    rw [add_sub_cancel_right, hmnorm] at ht
    linarith only [ht, hm, hu1]
  have hz0 : 0 < ‖(m : ℂ) + u‖ := hM0.trans_le hz
  have ha : ‖(M : ℂ) / ((m : ℂ) + u)‖ ≤ 1 := by
    rw [norm_div, hMnorm, div_le_iff₀ hz0, one_mul]
    exact hz
  have hb : ‖(M : ℂ) / (m : ℂ)‖ ≤ 1 := by
    rw [norm_div, hMnorm, hmnorm, div_le_iff₀ hm0, one_mul]
    exact hMm
  let a : ℂ := (M : ℂ) / ((m : ℂ) + u)
  let b : ℂ := (M : ℂ) / (m : ℂ)
  have hdiff : (a - b) * (m : ℂ) = -(a * u) := by
    have hne : (m : ℂ) + u ≠ 0 := norm_pos_iff.mp hz0
    have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    unfold a b
    field_simp <;> ring
  have hsub : ‖a - b‖ ≤ 1 / M ^ 4 := by
    apply le_of_mul_le_mul_right _ hm0
    calc
      ‖a - b‖ * m = ‖(a - b) * (m : ℂ)‖ := by rw [norm_mul, hmnorm]
      _ = ‖a‖ * ‖u‖ := by rw [hdiff, norm_neg, norm_mul]
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ ≤ (M⁻¹) ^ 3 := by rw [one_mul]; exact hu
      _ = 1 / M ^ 4 * M := by field_simp <;> ring
      _ ≤ 1 / M ^ 4 * m := mul_le_mul_of_nonneg_left hMm (by positivity)
  have hadd : ‖a + b‖ ≤ 2 := by
    refine (norm_add_le a b).trans ?_
    exact (add_le_add ha hb).trans (by norm_num)
  refine ⟨?_, ha⟩
  rw [Complex.ofReal_pow, Complex.ofReal_div]
  change ‖a ^ 2 - b ^ 2‖ ≤ 2 / M ^ 4
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, norm_mul]
  calc
    _ ≤ 1 / M ^ 4 * 2 := mul_le_mul hsub hadd (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Two node errors fit inside the radial regularization term for ρ = 1 - 1/M. -/
theorem radial_pair_error (M a b : ℝ) (hM : 4 ≤ M)
    (ha : a ≤ 2 / M ^ 4) (hb : b ≤ 2 / M ^ 4) :
    4 * (1 - 1 / M) * (a + b) ≤ (1 - (1 - 1 / M)) ^ 2 := by
  have hM0 : 0 < M := by linarith
  have hρ : 0 ≤ 1 - 1 / M := sub_nonneg.mpr
    ((div_le_iff₀ hM0).mpr (by linarith))
  have hρ' : 1 - 1 / M ≤ 1 := sub_le_self _ (by positivity)
  have hs : 16 ≤ M ^ 2 := by nlinarith
  calc
    _ ≤ 4 * (1 - 1 / M) * (2 / M ^ 4 + 2 / M ^ 4) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hb) (mul_nonneg (by norm_num) hρ)
    _ ≤ 4 * 1 * (2 / M ^ 4 + 2 / M ^ 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ' (by norm_num)) (by positivity)
    _ = 16 / M ^ 4 := by ring
    _ ≤ M ^ 2 / M ^ 4 := div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by rw [sub_sub_cancel]; field_simp <;> ring

end UniformOddZeta.Fourier
