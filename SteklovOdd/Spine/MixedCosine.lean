import Spine.EndpointChord

/-! The mixed first and third cosine moment is bounded by three times
the missing mass of the first cosine on the complementary arcs. -/

namespace SteklovOdd

theorem sine_mixed_defect {b : ℝ} (hb : 0 < b) :
    Real.sin b * (1 - Real.cos b) ≤ 3 * (b - Real.sin b) := by
  let f (r : ℝ) := 3 * r - 4 * Real.sin r + Real.sin (2 * r) / 2
  have hd (r : ℝ) : HasDerivAt f (2 * (1 - Real.cos r) ^ 2) r := by
    have he : 3 * 1 - 4 * Real.cos r + Real.cos (2 * r) * (2 * 1) / 2 =
        2 * (1 - Real.cos r) ^ 2 := by
      rw [Real.cos_two_mul]
      ring
    rw [← he]
    exact (((hasDerivAt_id' r).const_mul 3).sub ((Real.hasDerivAt_sin r).const_mul 4)).add
      (((hasDerivAt_id' r).const_mul 2).sin.div_const 2)
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  obtain ⟨r, _, he⟩ := exists_hasDerivAt_eq_slope f (fun r => 2 * (1 - Real.cos r) ^ 2)
    hb hc.continuousOn (fun r _ => hd r)
  have h := mul_nonneg zero_lt_two.le (sq_nonneg (1 - Real.cos r))
  rw [he, le_div_iff₀ (sub_pos.mpr hb), zero_mul,
    show f 0 = 0 by simp [f], sub_zero] at h
  unfold f at h
  rw [Real.sin_two_mul] at h
  linarith only [h]

theorem mixedCosine_bounds {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ Real.sin (Real.pi * t) * (1 + Real.cos (Real.pi * t)) ∧
    Real.sin (Real.pi * t) * (1 + Real.cos (Real.pi * t)) ≤
      3 * (1 - cosineFraction t) * Real.pi := by
  have hp := mul_pos Real.pi_pos ht.1
  have hu : Real.pi * t < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.pi_pos
  constructor
  · exact mul_nonneg (Real.sin_pos_of_pos_of_lt_pi hp hu).le
      (by linarith only [Real.neg_one_le_cos (Real.pi * t)])
  · have h := sine_mixed_defect (mul_pos Real.pi_pos (sub_pos.mpr ht.2))
    rw [mul_assoc, cosine_deficit_eq]
    rw [mul_sub Real.pi 1 t, mul_one, Real.sin_pi_sub, Real.cos_pi_sub, sub_neg_eq_add] at h
    rw [mul_sub Real.pi 1 t, mul_one, Real.sin_pi_sub]
    exact h

theorem third_mass_le_pi {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Real.pi * t + Real.sin (3 * (Real.pi * t)) / 3 ≤ Real.pi := by
  have hp := mul_pos Real.pi_pos (sub_pos.mpr ht.2)
  have h := Real.sin_le (x := 3 * (Real.pi * (1 - t))) (by linarith only [hp])
  have he : 3 * (Real.pi * (1 - t)) =
      (Real.pi - 3 * (Real.pi * t)) + 2 * Real.pi := by ring
  rw [he, Real.sin_add_two_pi, Real.sin_pi_sub] at h
  linarith only [h]

end SteklovOdd
