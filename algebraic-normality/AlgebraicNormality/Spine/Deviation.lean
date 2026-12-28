import AlgebraicNormality.Spine.Core

noncomputable section

open Filter Finset Topology

namespace AlgebraicNormality.Analytic

private lemma detector_log_lower {t u : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hu : |u| ≤ 1) :
    0 < 1 + t * u ∧ t * u - 2 * t ^ 2 ≤ Real.log (1 + t * u) := by
  have hv : |t * u| ≤ t := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le hu
  obtain ⟨hl, hr⟩ := abs_le.mp hv
  have hh : (1 : ℝ) / 2 ≤ 1 + t * u := by linarith
  have hp : 0 < 1 + t * u := by linarith
  have hs : (t * u) ^ 2 ≤ t ^ 2 := by
    have ha : 0 ≤ t + t * u := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) ha]
  refine ⟨hp, le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)⟩
  rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hp]
  nlinarith only [hs, mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

/-- A fixed positive deviation makes the product detector grow exponentially. -/
theorem exponential_detector {ε : ℝ} (he : 0 < ε) :
    ∃ t c : ℝ, 0 < t ∧ t < 1 ∧ 0 < c ∧
      ∀ (m : ℕ) (u : Fin m → ℝ), (∀ j, |u j| ≤ 1) →
        ε * (m : ℝ) ≤ ∑ j, u j →
        Real.exp (c * (m : ℝ)) ≤ ∏ j, (1 + t * u j) := by
  let t : ℝ := min (ε / 4) (1 / 2)
  have ht : 0 < t := by
    unfold t
    exact lt_min_iff.mpr ⟨by positivity, by norm_num⟩
  have ht' : t ≤ 1 / 2 := min_le_right _ _
  have htε : t ≤ ε / 4 := min_le_left _ _
  have hc : 0 < t * (ε - 2 * t) := mul_pos ht (by linarith)
  refine ⟨t, t * (ε - 2 * t), ht, by linarith, hc, ?_⟩
  intro m u hu hsum
  have hpoint := fun j => detector_log_lower ht ht' (hu j)
  have hp : 0 < ∏ j, (1 + t * u j) :=
    Finset.prod_pos fun j _ => (hpoint j).1
  apply (Real.le_log_iff_exp_le hp).mp
  rw [Real.log_prod (s := Finset.univ) (f := fun j => 1 + t * u j)
    (fun j _ => (hpoint j).1.ne')]
  calc
    t * (ε - 2 * t) * (m : ℝ) =
        t * (ε * (m : ℝ)) - (m : ℝ) * (2 * t ^ 2) := by ring
    _ ≤ t * (∑ j, u j) - (m : ℝ) * (2 * t ^ 2) :=
      sub_le_sub (mul_le_mul_of_nonneg_left hsum ht.le) le_rfl
    _ = ∑ j, (t * u j - 2 * t ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.sum_le_sum fun j _ => (hpoint j).2

/-- Exponential decay dominates every fixed power of a linearly scaled index. -/
theorem polynomial_exp_decay {c : ℝ} (hc : 0 < c) (r E : ℕ) :
    Tendsto (fun m : ℕ => (((r * m : ℕ) : ℝ) ^ E) / Real.exp (c * (m : ℝ)))
      atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt E
    (Real.one_lt_exp_iff.mpr hc)).const_mul ((r : ℝ) ^ E)
  rw [mul_zero] at h
  refine h.congr fun m => ?_
  change (r : ℝ) ^ E * ((m : ℝ) ^ E / Real.exp c ^ m) =
    ((r * m : ℕ) : ℝ) ^ E / Real.exp (c * (m : ℝ))
  rw [Nat.cast_mul, mul_pow, mul_div_assoc, mul_comm c, Real.exp_nat_mul]

end AlgebraicNormality.Analytic

end
