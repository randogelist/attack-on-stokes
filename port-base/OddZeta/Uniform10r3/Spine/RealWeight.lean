import OddZeta.Uniform10r3.Spine.RealSeries
import OddZeta.Uniform10r3.Spine.Hankel
import OddZeta.Uniform10r3.Spine.ComplexWeight

/-! Extract the exact power of the real sampling point from the weight. -/
noncomputable section
namespace UniformOddZeta.Sampling

theorem D_profile (a : ℕ) (m : ℝ) :
    D a m = m ^ (2 * a + 1) * profile a m := by
  by_cases hm : m = 0
  · subst m
    rw [D, zero_mul, zero_pow (show 2 * a + 1 ≠ 0 by omega), zero_mul]
  induction a with
  | zero => simp [D, profile]
  | succ a ih =>
    have hs : profile (a + 1) m = profile a m *
        (1 - ((↑(a + 1 : ℕ) : ℝ) / m) ^ 2) := by
      simp only [profile, Finset.prod_range_succ]
    have hf : (m - (↑(a + 1 : ℕ) : ℝ)) * (m + (↑(a + 1 : ℕ) : ℝ)) =
        m ^ 2 * (1 - ((↑(a + 1 : ℕ) : ℝ) / m) ^ 2) := by
      field_simp <;> ring
    rw [D_succ, ih, hs, hf, show 2 * (a + 1) + 1 = (2 * a + 1) + 2 by omega,
      pow_add m (2 * a + 1) 2]
    ring

theorem wc_real_weight (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (m : ℝ)
    (hm : (M t : ℝ) < m) :
    ‖wc r t (m : ℂ)‖ * m ^ (4 * halfDegree r t) =
      profile (M t) m ^ r / profile (poleEnd t) m ^ cutoff r /
        m ^ (2 * width r + 1) := by
  have hp : 0 < m := lt_of_le_of_lt (Nat.cast_nonneg _) hm
  have ha : (poleEnd t : ℝ) < m := by
    refine lt_of_le_of_lt ?_ hm
    exact_mod_cast (show poleEnd t ≤ M t by unfold poleEnd M; omega)
  have hw : 0 ≤ weight r t m :=
    (div_pos (mul_pos hp (pow_pos (D_pos _ _ hm) r))
      (pow_pos (D_pos _ _ ha) (cutoff r))).le
  have hd : (2 * poleEnd t + 1) * cutoff r =
      1 + (2 * M t + 1) * r + 4 * halfDegree r t + (2 * width r + 1) := by
    have hc : cutoff r = r + 2 * width r + 2 := rfl
    nlinarith only [degree_identity r t hr h3, hc]
  have he : (m ^ (2 * poleEnd t + 1)) ^ cutoff r =
      m * (m ^ (2 * M t + 1)) ^ r * m ^ (4 * halfDegree r t) *
        m ^ (2 * width r + 1) := by
    rw [← pow_mul m (2 * poleEnd t + 1) (cutoff r), ← pow_mul m (2 * M t + 1) r, hd]
    simp only [pow_add, pow_one]
  rw [wc_ofReal, Complex.norm_of_nonneg hw]
  unfold weight
  rw [div_mul_eq_mul_div, div_div,
    div_eq_div_iff (pow_ne_zero _ (D_pos _ _ ha).ne')
      (mul_ne_zero (pow_ne_zero _ (profile_pos _ _ ha).ne') (pow_ne_zero _ hp.ne')),
    D_profile, D_profile, mul_pow, mul_pow, he]
  ring

end UniformOddZeta.Sampling
