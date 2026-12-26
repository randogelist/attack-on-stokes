import Spine.HalfScreen

/-! Any vector supported above the reciprocal threshold is covered by
the unweighted orthogonality identity. Only finitely many low frequencies
can prevent this for a fixed positive mass fraction. -/

namespace SteklovOdd

open Set

theorem halfNormSq_le_of_support {t : ℝ} (v : ℕ → ℝ) (N : ℕ)
    (h : ∀ i ∈ Finset.range N, v i ≠ 0 → 1 ≤ oddCosRecip t * ((i+1 : ℕ) : ℝ)) :
    halfNormSq v N ≤ oddCosRecip t * halfCost v N := by
  rw [halfNormSq, halfCost, mul_left_comm (oddCosRecip t), Finset.mul_sum
    (s := Finset.range N) (f := fun i => ((i+1 : ℕ) : ℝ) * (v i)^2)]
  apply mul_le_mul_of_nonneg_left _ Real.pi_div_two_pos.le
  refine Finset.sum_le_sum ?_
  intro i hi
  by_cases hv : v i = 0
  · simp [hv]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (h i hi hv)

theorem halfEstimate_high {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    (v : ℕ → ℝ) (N : ℕ)
    (h : ∀ i ∈ Finset.range N, v i ≠ 0 → 1 ≤ oddCosRecip t * ((i+1 : ℕ) : ℝ)) :
    halfMass w (halfSeries v N) ≤ oddCosRecip t * halfCost v N := by
  refine (hw.mass_le (continuous_halfSeries v N)).trans ?_
  rw [halfSeries_sq]
  exact halfNormSq_le_of_support v N h

theorem halfEstimate_no_first {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : 1 / 2 ≤ oddCosRecip t)
    (v : ℕ → ℝ) (N : ℕ) (hv : v 0 = 0) :
    halfMass w (halfSeries v N) ≤ oddCosRecip t * halfCost v N := by
  apply halfEstimate_high hw
  intro i _ hi
  have hn : 2 ≤ ((i+1 : ℕ) : ℝ) := by
    have him : 2 ≤ i + 1 := by
      by_contra h
      exact hi (by rw [show i = 0 by omega, hv])
    exact_mod_cast him
  exact (show 1 ≤ oddCosRecip t * 2 by linarith only [ht']).trans
    (mul_le_mul_of_nonneg_left hn (oddCosRecip_bounds ht).1.le)

/-- Every single higher harmonic is controlled for every interior mass.
Use the uniform envelope below the threshold of the orthogonality bound. -/
theorem halfEstimate_single_high {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) {j N : ℕ} (hj : 0 < j) (hN : j < N)
    (hv : ∀ i ∈ Finset.range N, i ≠ j → v i = 0) :
    halfMass w (halfSeries v N) ≤ oddCosRecip t * halfCost v N := by
  have htF : t ≤ oddCosRecip t := by
    have hπ := mul_lt_mul_of_pos_left ht.2 Real.pi_pos
    rw [mul_one] at hπ
    exact (le_add_of_nonneg_right (div_nonneg
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) hπ).le
        Real.pi_pos.le)).trans (oddCosRecip_cosine_bound ht)
  have he : halfEnvelope v N = |v j| := by
    unfold halfEnvelope
    exact Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hN)
      (fun i hi hij => by rw [hv i hi hij, abs_zero])
  have hc : halfCost v N = Real.pi / 2 * (((j + 1 : ℕ) : ℝ) * (v j)^2) := by
    unfold halfCost
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hN)
      (fun i hi hij => by simp [hv i hi hij])]
  have h := hw.excess_le (continuous_halfSeries v N) 0 (halfEnvelope v N ^ 2)
  rw [excess_envelope, he, sq_abs] at h
  simp only [sub_zero] at h
  refine h.trans ?_
  rw [hc]
  have hn : (2 : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j+1 by omega)
  have hp := mul_le_mul htF hn zero_lt_two.le (oddCosRecip_bounds ht).1.le
  linarith only [mul_le_mul_of_nonneg_right hp (mul_nonneg Real.pi_pos.le (sq_nonneg (v j)))]

end SteklovOdd
