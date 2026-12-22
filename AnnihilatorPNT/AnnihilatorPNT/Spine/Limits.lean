import AnnihilatorPNT.Spine.Primes

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace AnnihilatorPNT

theorem bernoulli_continuous : Continuous bernoulli := by
  refine Metric.continuous_iff.mpr ?_
  intro x ε hε
  refine ⟨ε, hε, ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  exact (bernoulli_lipschitz _ _).trans_lt hy

theorem bernoulli_mean : (∫ t in (0 : ℝ)..1, bernoulli t) = 0 := by
  have he : (∫ t in (0 : ℝ)..1, bernoulli t) =
      ∫ t in (0 : ℝ)..1, (t ^ 2 - t) + 1 / 6 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    change bernoulli t = (t ^ 2 - t) + 1 / 6
    rcases ht.2.eq_or_lt with h | h
    · norm_num [h, bernoulli]
    · rw [bernoulli, Int.fract_eq_self.mpr ⟨ht.1, h⟩]
  have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have hp : IntervalIntegrable (fun t : ℝ => t ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  rw [he, intervalIntegral.integral_add (hp.sub hi)
      (intervalIntegrable_const (c := (1 / 6 : ℝ))),
    intervalIntegral.integral_sub hp hi, integral_pow, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num

theorem slope_irrational {s : Family} {Z : ℕ → ℝ} {α : ℝ}
    (hv : LinearEquidistribution) (hs : Thin s) (hZ : Phase Z α) (ha : Irrational α) :
    Slope s Z 0 := by
  apply move_phase (mass_of_linear hv) hs hZ
  have hp : ∀ t, bernoulli (t + 1) = bernoulli t := by
    intro t
    simp only [bernoulli, Int.fract_add_one]
  have h := hv α ha bernoulli bernoulli_continuous hp
  rw [bernoulli_mean] at h
  exact h

theorem irrational_response {s : Family} {Z : ℕ → ℝ} {α : ℝ}
    (hv : LinearEquidistribution) (hs : Thin s) (hZ : Phase Z α) (ha : Irrational α) :
    Response s Z 0 := by
  simpa only [mul_zero] using response_of_slope (slope_irrational hv hs hZ ha)

/-- For an integer phase the constant summand B₂(0) = 1/6 suffices. -/
theorem integer_response {s : Family} {Z : ℕ → ℝ} {a : ℤ}
    (hm : Mass) (hs : Thin s) (hZ : Phase Z (a : ℝ)) :
    Response s Z (Real.log 2 / 3) := by
  have hc : Slope .primes (fun _ => (a : ℝ)) (1 / 6) := by
    have he (n : ℕ) : bernoulli ((n : ℝ) * (a : ℝ)) = 1 / 6 := by
      rw [← Int.cast_natCast n, ← Int.cast_mul, bernoulli, Int.fract_intCast]
      ring
    have h := Filter.Tendsto.mul_const (1 / 6 : ℝ) hm
    rw [one_mul] at h
    refine h.congr' (Eventually.of_forall fun x => ?_)
    simp only [W, weight, stair, he, ← Finset.sum_mul]
    <;> ring
  have h := response_of_slope (move_phase hm hs hZ hc)
  rwa [show 2 * Real.log 2 * (1 / 6) = Real.log 2 / 3 by ring] at h

theorem log_third_ne : Real.log 2 / 3 ≠ 0 :=
  (div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (by norm_num : (0 : ℝ) < 3)).ne'

/-- The arithmetic input for the exact rational coefficient is a finite identity. -/
def rationalSlope (q : ℚ) : ℝ :=
  (-1 : ℝ) ^ q.den.primeFactors.card *
    (∏ p ∈ q.den.primeFactors, (p : ℝ)) / (6 * (q.den : ℝ) ^ 2)

def UnitMoment : Prop := ∀ q : ℚ, unitMean q = rationalSlope q

theorem rationalSlope_ne (q : ℚ) : rationalSlope q ≠ 0 := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hp : (∏ p ∈ q.den.primeFactors, (p : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p h
    exact_mod_cast (Nat.pos_of_mem_primeFactors h).ne'
  unfold rationalSlope
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hp)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hd))

theorem slope_rational {s : Family} {Z : ℕ → ℝ} (q : ℚ)
    (hap : AP primeWeight) (hu : UnitMoment) (hs : Thin s) (hZ : Phase Z (q : ℝ)) :
    Slope s Z (rationalSlope q) := by
  apply move_phase (ap_pnt hap) hs hZ
  rw [← hu q]
  exact ap_bernoulli hap q

end AnnihilatorPNT

end
