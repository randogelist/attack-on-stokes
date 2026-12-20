import FRONTIER_PRIME.Euler.MomentLaw

/-! A pointwise theta transformation on the positive half-line gives
reflection of the associated measure and preserves the moment formula. -/

namespace FrontierPrime.Expanded
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

private theorem negated_density {d : ℝ → ℝ≥0∞} (hd : Measurable d) :
    (volume.withDensity d).map (fun t : ℝ => -t) =
      volume.withDensity (fun t => d (-t)) := by
  have hn : Measurable (fun t : ℝ => -t) := by fun_prop
  have hd' : Measurable (fun t : ℝ => d (-t)) := hd.comp hn
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hn hs, withDensity_apply _ (hn hs), withDensity_apply _ hs]
  simpa only [neg_neg] using
    (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage hs hd'

theorem reflection_of_density {k : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hm : Measurable k) (hk : ∀ t, 0 ≤ k t)
    (h : ∀ t : ℝ, 0 < t → k (-t) = Real.exp t * k t + a * (Real.exp t - 1)) :
    ReflectMeasure (volume.withDensity (fun t => ENNReal.ofReal (k t))) a := by
  have hd : Measurable (fun t => ENNReal.ofReal (k t)) := hm.ennreal_ofReal
  have he : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp t)) := by fun_prop
  refine ⟨measure_singleton _, ?_⟩
  rw [negated_density hd, restrict_withDensity measurableSet_Ioi,
    restrict_withDensity measurableSet_Ioi, ← withDensity_mul _ hd he,
    ← withDensity_add_left (hd.mul he)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hp : 0 ≤ a * (Real.exp t - 1) :=
    mul_nonneg ha (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht'.le))
  change ENNReal.ofReal (k (-t)) =
    ENNReal.ofReal (k t) * ENNReal.ofReal (Real.exp t) +
      ENNReal.ofReal (a * (Real.exp t - 1))
  rw [h t ht',
    ENNReal.ofReal_add (mul_nonneg (Real.exp_pos t).le (hk t)) hp,
    ENNReal.ofReal_mul (Real.exp_pos t).le, mul_comm (ENNReal.ofReal (Real.exp t))]

theorem density_moment {k : ℝ → ℝ} (hm : Measurable k) (hk : ∀ t, 0 ≤ k t)
    (x : ℝ) (hi : Integrable (fun t : ℝ => k t * Real.exp (x * t))) :
    Integrable (fun t : ℝ => Real.exp (x * t))
        (volume.withDensity (fun t => ENNReal.ofReal (k t))) ∧
      (∫ t : ℝ, Real.exp (x * t) ∂(volume.withDensity (fun t => ENNReal.ofReal (k t)))) =
        ∫ t : ℝ, k t * Real.exp (x * t) := by
  have hfin : ∀ᵐ t ∂volume, ENNReal.ofReal (k t) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hw : (fun t => (ENNReal.ofReal (k t)).toReal • Real.exp (x * t)) =
      (fun t => k t * Real.exp (x * t)) := by
    funext t
    rw [ENNReal.toReal_ofReal (hk t), smul_eq_mul]
  rw [integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal hfin,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal hfin, hw]
  exact ⟨hi, rfl⟩

end FrontierPrime.Expanded
