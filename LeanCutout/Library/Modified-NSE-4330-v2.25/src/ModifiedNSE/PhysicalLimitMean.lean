import ModifiedNSE.PhysicalLimitVelocity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The Fourier reconstruction has the prescribed physical spatial mean. -/

set_option autoImplicit false

namespace ModifiedNSE.PhysicalLimitVelocity
noncomputable section

open Set MeasureTheory
open scoped BigOperators ENNReal

variable {d : ℕ}

private theorem volume_eq_product_haar :
    (volume : Measure (Periodic.Torus d)) =
      Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  have hc : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa only [ENNReal.ofReal_one, one_smul] using
      (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
  rw [hc]

private theorem character_integral_zero (k : Mode d) (hk : k ≠ 0) :
    (∫ x : Periodic.Torus d, UnitAddTorus.mFourier k x) = 0 := by
  rw [volume_eq_product_haar, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    integral_fintype_prod_eq_prod
      (μ := fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (fun i (x : UnitAddCircle) => fourier (k i) x)]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hki : k i ≠ 0 := hi
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
    (f := fun x : UnitAddCircle => fourier (k i) x)
    (fourier_add_half_inv_index hki (zero_lt_one : (0 : ℝ) < 1))

theorem term_norm (b : Mode d → ℂ) (k : Mode d) (x : Periodic.Torus d) :
    ‖UnitAddTorus.mFourier k x * b k‖ = ‖b k‖ := by
  simp only [norm_mul, UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod,
    fourier_apply, Circle.norm_coe, Finset.prod_const_one, one_mul]

theorem scalar_continuous {b : Mode d → ℂ} (hb : Summable (fun k => ‖b k‖)) :
    Continuous (PhysicalFourierSynthesis.scalar b) :=
  continuous_tsum (fun k => (UnitAddTorus.mFourier k).continuous.mul continuous_const)
    hb (fun k x => (term_norm b k x).le)

theorem scalar_mean_zero {b : Mode d → ℂ} (hb : Summable (fun k => ‖b k‖))
    (h0 : b 0 = 0) : (∫ x : Periodic.Torus d, PhysicalFourierSynthesis.scalar b x) = 0 := by
  let F : Mode d → Periodic.Torus d → ℂ := fun k x => UnitAddTorus.mFourier k x * b k
  have hi (k : Mode d) : Integrable (F k) volume :=
    ((UnitAddTorus.mFourier k).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn : Summable (fun k => ∫ x : Periodic.Torus d, ‖F k x‖) := by
    have he (k : Mode d) : (∫ x : Periodic.Torus d, ‖F k x‖) =
        (volume : Measure (Periodic.Torus d)).real univ * ‖b k‖ := by
      simp only [F, term_norm, integral_const, smul_eq_mul]
    simp_rw [he]
    exact hb.mul_left _
  have hz (k : Mode d) : (∫ x : Periodic.Torus d, F k x) = 0 := by
    by_cases hk : k = 0
    · simp [F, hk, h0]
    · change (∫ x : Periodic.Torus d, UnitAddTorus.mFourier k x * b k) = 0
      rw [integral_mul_const, character_integral_zero k hk, zero_mul]
  calc
    _ = ∑' k, ∫ x : Periodic.Torus d, F k x :=
      (integral_tsum_of_summable_integral_norm hi hn).symm
    _ = 0 := by simp only [hz, tsum_zero]

/-- Vanishing of the mean Fourier coefficient is the physical vector mean-zero condition
for absolutely convergent synthesis, in every dimension. -/
theorem synthesis_mean_zero (c : Coeff d) (hc : ∀ i, Summable (fun k => ‖c k i‖))
    (h0 : ∀ i, c 0 i = 0) :
    (∫ x, PhysicalFourierSynthesis.field c x) = 0 := by
  have hcont : Continuous (PhysicalFourierSynthesis.field c) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi (fun i =>
      Complex.continuous_re.comp (scalar_continuous (hc i))))
  have hi := hcont.integrable_of_hasCompactSupport (μ := (volume : Measure (Periodic.Torus d)))
    (HasCompactSupport.of_compactSpace _)
  apply PiLp.ext
  intro i
  let L : Periodic.Space d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  change L (∫ x, PhysicalFourierSynthesis.field c x) = 0
  rw [← L.integral_comp_comm hi]
  change (∫ x : Periodic.Torus d, (PhysicalFourierSynthesis.scalar (fun k => c k i) x).re) = 0
  have hscalar := (scalar_continuous (hc i)).integrable_of_hasCompactSupport
    (μ := (volume : Measure (Periodic.Torus d))) (HasCompactSupport.of_compactSpace _)
  calc
    _ = (∫ x : Periodic.Torus d, PhysicalFourierSynthesis.scalar (fun k => c k i) x).re :=
      Complex.reCLM.integral_comp_comm hscalar
    _ = 0 := by rw [scalar_mean_zero (hc i) (h0 i), Complex.zero_re]

/-- The velocity reconstructed at the datum's explicit viscosity has zero mean at every
forward time. -/
theorem mean_zero (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
    {t : ℝ} (ht : 0 ≤ t) : (∫ x, velocity g t x) = 0 := by
  unfold velocity
  apply synthesis_mean_zero (GalerkinCoefficientLimit.coeff g t) _ (GalerkinCoefficientLimit.coeff_zero_mode g ht)
  intro i
  obtain ⟨_, _, hb⟩ := GalerkinCoefficientLimit.all_orders a ha 0
  have hs : Summable (Wiener.mass (GalerkinCoefficientLimit.coeff g t)) := by
    simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using (hb g t ht).1
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_ hs
  intro k
  exact Finset.single_le_sum (fun j _ => norm_nonneg (GalerkinCoefficientLimit.coeff g t k j))
    (Finset.mem_univ i)

end
end ModifiedNSE.PhysicalLimitVelocity
