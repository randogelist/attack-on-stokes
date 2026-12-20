import FRONTIER_PRIME.Euler.MomentLaw

/-! Push the measure exp(-u) du/u on the positive half-line forward by
u ↦ b log u. Its exponential moments are Euler's gamma integrals. -/

namespace FrontierPrime.Expanded
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem gamma_moments (b : ℝ) (hb : 0 < b) :
    MomentLaw (fun x : ℝ => Complex.Gamma (((b * x : ℝ) : ℂ))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let d : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.exp (-u) / u)
  let φ : ℝ → ℝ := fun u => b * Real.log u
  have hd : Measurable d := by unfold d; fun_prop
  have hdf : ∀ᵐ u ∂μ, d u < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hφ : AEMeasurable φ (μ.withDensity d) := by unfold φ; fun_prop
  refine ⟨(μ.withDensity d).map φ, ?_, ?_⟩
  · unfold μ
    infer_instance
  intro x hx
  have hbx : 0 < b * x := mul_pos hb (by linarith only [hx])
  have hg : AEStronglyMeasurable (fun t : ℝ => Real.exp (x * t)) ((μ.withDensity d).map φ) :=
    (show Continuous (fun t : ℝ => Real.exp (x * t)) by fun_prop).aestronglyMeasurable
  have he :
      (fun u => (d u).toReal • Real.exp (x * φ u)) =ᵐ[μ]
        (fun u : ℝ => Real.exp (-u) * u ^ (b * x - 1)) := by
    have hu0 : ∀ᵐ u ∂μ, u ∈ Set.Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
    filter_upwards [hu0] with u hu
    change (0 : ℝ) < u at hu
    dsimp only [d, φ]
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hu.le), smul_eq_mul,
      Real.rpow_sub_one hu.ne', Real.rpow_def_of_pos hu,
      show x * (b * Real.log u) = Real.log u * (b * x) by ring]
    ring
  constructor
  · refine (integrable_map_measure hg hφ).mpr ?_
    rw [integrable_withDensity_iff_integrable_smul' hd hdf]
    have hi : Integrable (fun u : ℝ => Real.exp (-u) * u ^ (b * x - 1)) μ :=
      Real.GammaIntegral_convergent hbx
    exact hi.congr he.symm
  · rw [integral_map hφ hg, integral_withDensity_eq_integral_toReal_smul hd hdf,
      integral_congr_ae he]
    dsimp only
    rw [Complex.Gamma_ofReal, Real.Gamma_eq_integral hbx]

end FrontierPrime.Expanded
