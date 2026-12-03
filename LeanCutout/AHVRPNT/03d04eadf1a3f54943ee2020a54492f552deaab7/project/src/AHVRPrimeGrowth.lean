import AHVRPrimeTail

/-! Convergence of the endpoint and integrability of the remainder in the
centred partial-summation identity, at every fixed s to the right of 1/2. -/

noncomputable section

open Filter Topology MeasureTheory Set

namespace AHVR.PrimeReconstruction

theorem endpoint_tendsto_zero_of_sqrtLogSquared {E : ℝ → ℂ} (L C : ℝ) {s : ℂ}
    (hs : 1 / 2 < s.re) (hE : ∀ᶠ x : ℝ in atTop,
      ‖E x‖ ≤ C * (L + Real.log x) ^ 2 * x ^ (1 / 2 : ℝ)) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ (-s) * E x) atTop (𝓝 0) := by
  let a := s.re - 1 / 2
  have ha : 0 < a := sub_pos.mpr hs
  have h (k : ℕ) := logPow_rpowNeg_tendsto ha k
  have hsum : Tendsto (fun x : ℝ => C * (L + Real.log x) ^ 2 * x ^ (-a)) atTop (𝓝 0) := by
    have hh := ((((h 0).mul_const (C * L ^ 2)).add
      ((h 1).mul_const (2 * C * L))).add ((h 2).mul_const C))
    simp only [zero_mul, zero_add] at hh
    apply hh.congr
    intro x
    change ((Real.log x) ^ 0 * x ^ (-a)) * (C * L ^ 2) +
        ((Real.log x) ^ 1 * x ^ (-a)) * (2 * C * L) +
        ((Real.log x) ^ 2 * x ^ (-a)) * C = C * (L + Real.log x) ^ 2 * x ^ (-a)
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hsum
  filter_upwards [hE, eventually_gt_atTop (0 : ℝ)] with x herr hx
  change ‖(x : ℂ) ^ (-s) * E x‖ ≤ C * (L + Real.log x) ^ 2 * x ^ (-a)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  calc
    _ ≤ x ^ (-s).re * (C * (L + Real.log x) ^ 2 * x ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left herr (Real.rpow_nonneg hx.le _)
    _ = C * (L + Real.log x) ^ 2 * (x ^ (-s).re * x ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx, Complex.neg_re,
        show -s.re + 1 / 2 = -(s.re - 1 / 2) by ring]

theorem mellinIntegrand_integrable_of_sqrtLogSquared {E : ℝ → ℂ} (L C : ℝ) {s : ℂ}
    (hs : (1 / 2 : ℝ) < s.re) (hm : Measurable E)
    (hE : ∀ t ∈ Ioi (1 : ℝ), ‖E t‖ ≤ C * (L + Real.log t) ^ 2 * t ^ (1 / 2 : ℝ)) :
    IntegrableOn (fun t : ℝ => E t * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) := by
  obtain ⟨hi, _⟩ := logSquareTail_integral L (X := 1) zero_lt_one (sub_pos.mpr hs)
  have hpow : Measurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) :=
    Complex.continuous_ofReal.measurable.pow measurable_const
  apply (hi.const_mul C).mono' (hm.mul hpow).aestronglyMeasurable
  refine (ae_restrict_iff' measurableSet_Ioi).mpr <| .of_forall ?_
  intro t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  change ‖E t * (t : ℂ) ^ (-(s + 1))‖ ≤ C * ((L + Real.log t) ^ 2 *
    t ^ (-(s.re - 1 / 2) - 1))
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  calc
    _ ≤ (C * (L + Real.log t) ^ 2 * t ^ (1 / 2 : ℝ)) * t ^ (-(s + 1)).re :=
      mul_le_mul_of_nonneg_right (hE t ht) (Real.rpow_nonneg ht0.le _)
    _ = C * ((L + Real.log t) ^ 2 * (t ^ (1 / 2 : ℝ) * t ^ (-(s + 1)).re)) := by ring
    _ = _ := by
      rw [← Real.rpow_add ht0, show (1 / 2 : ℝ) + (-(s + 1)).re = -(s.re - 1 / 2) - 1 by
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; ring]

end AHVR.PrimeReconstruction
