import Spine.Bridges.DimensionalGGHMMSM
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Exact order-one spectral dissipation calibration

This module deliberately depends on the original dimensional MMSM
module rather than the unverified O5 comparison/cutoff candidates.
The Fourier transforms, physical measures and H^1 charges are exactly
those of the existing MMSM source.

The pointwise derivative multiplier is not inferred just from the
finiteness of a spectral charge. We separate (i) distributional
Fourier differentiation, (ii) Plancherel and the finite coordinate
sum, and (iii) transport to the actual gradient witnesses.

The remaining native integration-by-parts, density and converse
realization lemmas are explicit. Source preparation only.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter FourierTransform LineDeriv
open scoped ENNReal Topology SchwartzMap FourierTransform InnerProductSpace BigOperators
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

abbrev CVec (d : ℕ) := EuclideanSpace ℂ (Fin d)

def derivativeSymbol (d : ℕ) (j : Fin d) (ξ : Vec d) : ℂ :=
  ((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I

theorem derivativeSymbol_zero (d : ℕ) (j : Fin d) :
    derivativeSymbol d j 0 = 0 := by
  simp [derivativeSymbol]

/-- The factor 2π is retained, and the sum is over derivative
directions, independently of the velocity component index. -/
theorem derivativeSymbol_norm_sum (d : ℕ) (ξ : Vec d) (z : CVec d) :
    (∑ j : Fin d, ‖derivativeSymbol d j ξ • z‖ ^ 2) =
      (2 * Real.pi * ‖ξ‖)^2 * ‖z‖^2 := by
  calc
    _ = ∑ j : Fin d, ((2 * Real.pi)^2 * (ξ j)^2) * ‖z‖^2 := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [derivativeSymbol, norm_smul, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    _ = (2 * Real.pi)^2 * (∑ j : Fin d, (ξ j)^2) * ‖z‖^2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ) ξ]
      simp only [Real.norm_eq_abs, sq_abs, mul_pow]

theorem complexify_coordinate (d : ℕ) (x : Vec d) (j : Fin d) :
    complexify d x j = (x j : ℂ) := rfl

theorem complexify_norm_eq (d : ℕ) (x : Vec d) :
    ‖complexify d x‖ = ‖x‖ := by
  have H : ‖complexify d x‖^2 = ‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℂ) (complexify d x),
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ) x]
    simp only [complexify_coordinate, Complex.norm_real]
  nlinarith only [H, norm_nonneg (complexify d x), norm_nonneg x]

private theorem complexifyLp_norm {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (d : ℕ) (a : Lp (Vec d) 2 μ) :
    ‖(complexify d).compLp a‖ = ‖a‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [(complexify d).coeFn_compLp a] with x hx
  rw [hx, complexify_norm_eq]

theorem wholeFourier_norm_eq (d : ℕ) (a : Field (euclidean d)) :
    ‖wholeFourier d a‖ = ‖a‖ := by
  unfold wholeFourier
  rw [LinearIsometryEquiv.norm_map]
  exact complexifyLp_norm _ d a

/-- Work with the extended-valued integral until finiteness is proved. -/
theorem lp2_sq_lintegral {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] (μ : Measure A) (f : Lp E 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ) = ENNReal.ofReal (‖f‖^2) := by
  have he : ∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ =
      ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂μ := by
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
    exact (ENNReal.rpow_natCast _ 2).symm
  have hn : ENNReal.ofReal (‖f‖^2) = ‖f‖ₑ ^ (2:ℝ) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
    exact (ENNReal.rpow_natCast _ 2).symm
  rw [he, hn, Lp.enorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by simp : (2:ℝ≥0∞) ≠ ⊤)]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_mul]
  norm_num

/-- The physical witness gradient energy is a finite sum of L²
norms, independent of the chosen representatives. -/
theorem physical_gradient_energy {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] (M : Space d Ω)
    (g : Fin d → Ω → Vec d) (hg : ∀ j, MemLp (g j) 2 M.μ) :
    ENNReal.ofReal (∫ x, ∑ j, ‖g j x‖^2 ∂M.μ) =
      ∑ j, ENNReal.ofReal (‖(hg j).toLp (g j)‖^2) := by
  have hi (j : Fin d) : Integrable (fun x => ‖g j x‖^2) M.μ :=
    ((hg j).norm.integrable_sq)
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum _ (fun j _ => hi j))
    (Eventually.of_forall fun x => Finset.sum_nonneg fun j _ => sq_nonneg _)]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [lintegral_finsetSum' _ (fun j _ => (hi j).aemeasurable.ennreal_ofReal)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← lp2_sq_lintegral M.μ ((hg j).toLp (g j))]
  apply lintegral_congr_ae
  filter_upwards [(hg j).coeFn_toLp] with x hx
  rw [hx]

/-- Exact full-volume dissipation once the actual L² weak derivatives
have their Fourier multiplier identity. No spectral bound or
relaxation is substituted for equality. -/
theorem wholeSq_eq_gradient_energy (d : ℕ) (u : Field (euclidean d))
    (g : Fin d → Field (euclidean d))
    (h : ∀ j, ∀ᵐ ξ ∂(volume : Measure (Vec d)),
      wholeFourier d (g j) ξ = derivativeSymbol d j ξ • wholeFourier d u ξ) :
    wholeSq d 2 u = ∑ j, ENNReal.ofReal (‖g j‖^2) := by
  classical
  have hAll : ∀ᵐ ξ ∂(volume : Measure (Vec d)), ∀ j,
      wholeFourier d (g j) ξ = derivativeSymbol d j ξ • wholeFourier d u ξ :=
    ae_all_iff.mpr h
  have hm (j : Fin d) :
      AEMeasurable (fun ξ => ENNReal.ofReal (‖wholeFourier d (g j) ξ‖^2))
        (volume : Measure (Vec d)) :=
    ((wholeFourier d (g j)).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  calc
    wholeSq d 2 u =
        ∫⁻ ξ : Vec d, ∑ j, ENNReal.ofReal (‖wholeFourier d (g j) ξ‖^2) := by
      unfold wholeSq
      apply lintegral_congr_ae
      filter_upwards [hAll] with ξ hξ
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      simp_rw [hξ]
      rw [derivativeSymbol_norm_sum]
    _ = ∑ j, ∫⁻ ξ : Vec d, ENNReal.ofReal (‖wholeFourier d (g j) ξ‖^2) :=
      lintegral_finsetSum' _ (fun j _ => hm j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [lp2_sq_lintegral, wholeFourier_norm_eq]

/-- The periodic calculation retains the zero-mode convention of
torusSq. A genuine derivative has zero coefficient at k=0, so no
extra mean-zero assumption on the undifferentiated field is used.
The vector Parseval adapter is supplied separately below the physical
derivative identity, to keep those two analytic tasks distinct. -/
theorem torusSq_eq_gradient_energy_of_parseval (d : ℕ)
    (u : Field (periodic d)) (g : Fin d → Field (periodic d))
    (parseval : ∀ a : Field (periodic d),
      (∑' k : Fin d → ℤ, ENNReal.ofReal (‖torusFourier d a k‖^2)) =
        ENNReal.ofReal (‖a‖^2))
    (h : ∀ j k, torusFourier d (g j) k =
      derivativeSymbol d j (latticeVector d k) • torusFourier d u k) :
    torusSq d 2 u = ∑ j, ENNReal.ofReal (‖g j‖^2) := by
  classical
  unfold torusSq
  calc
    _ = ∑' k : Fin d → ℤ, ∑ j : Fin d,
        ENNReal.ofReal (‖torusFourier d (g j) k‖^2) := by
      apply tsum_congr
      intro k
      by_cases hk : k = 0
      · subst k
        have h0 : latticeVector d (0 : Fin d → ℤ) = 0 := by
          ext i
          simp [latticeVector]
        simp [h, h0, derivativeSymbol_zero]
      · rw [if_neg hk, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        simp_rw [h]
        rw [derivativeSymbol_norm_sum]
    _ = ∑ j : Fin d, ∑' k : Fin d → ℤ,
        ENNReal.ofReal (‖torusFourier d (g j) k‖^2) := by
      simpa only [tsum_fintype] using
        (ENNReal.tsum_comm (f:=fun (k : Fin d → ℤ) (j : Fin d) =>
          ENNReal.ofReal (‖torusFourier d (g j) k‖^2)))
    _ = _ := by simp_rw [parseval]

/-- Exact native temporal dissipation once the spatial Fourier
identification holds on the a.e. set in the original Witness.
The result is for the original velocity, not a regularized path. -/
theorem witness_dissipation_of_spatial_identity {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] (M : Space d Ω)
    (G : Field M → ℝ≥0∞)
    (calibrate : ∀ (u : Field M) (raw : Ω → Vec d)
      (g : Fin d → Ω → Vec d),
      ((fun x => u x) =ᵐ[M.μ] raw) →
      (hg : ∀ j, MemLp (g j) 2 M.μ) → weakGradient M raw g →
      G u = ∑ j, ENNReal.ofReal (‖(hg j).toLp (g j)‖^2))
    {ν : ℝ} {a : Field M} (p : LHPath M ν a) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      G (p.1 t) = ENNReal.ofReal (dissip M p.2.grad t) := by
  filter_upwards [p.2.gradient, ae_restrict_mem measurableSet_Ici] with t ht ht0
  rw [calibrate (p.1 t) (p.2.raw t) (p.2.grad t)
    (p.2.represents t ht0) ht.1 ht.2]
  exact (physical_gradient_energy M (p.2.grad t) ht.1).symm

section Distribution

/-- The existing L² transform agrees with the tempered distribution
transform. Differentiating a genuine distribution therefore produces
the actual multiplier identity in the tempered distribution space. -/
theorem wholeFourier_derivative_distribution
    (d : ℕ) (j : Fin d) (u g : Field (euclidean d))
    (h : ∂_{EuclideanSpace.single j (1:ℝ)}
        (((complexify d).compLp u : Lp (CVec d) 2 (volume : Measure (Vec d))) :
          𝓢'(Vec d,CVec d)) =
        (((complexify d).compLp g : Lp (CVec d) 2 (volume : Measure (Vec d))) :
          𝓢'(Vec d,CVec d))) :
    (wholeFourier d g : 𝓢'(Vec d,CVec d)) =
      (2 * (Real.pi : ℂ) * Complex.I) • TemperedDistribution.smulLeftCLM (CVec d)
        (fun ξ : Vec d => (⟪ξ,EuclideanSpace.single j 1⟫_ℝ : ℂ))
        (wholeFourier d u : 𝓢'(Vec d,CVec d)) := by
  let f : Lp (CVec d) 2 (volume : Measure (Vec d)) := (complexify d).compLp u
  let v : Lp (CVec d) 2 (volume : Measure (Vec d)) := (complexify d).compLp g
  -- Use the actual L²-to-tempered-distribution compatibility.
  change ((𝓕 v : Lp (CVec d) 2 (volume : Measure (Vec d))) :
      𝓢'(Vec d,CVec d)) =
      (2 * (Real.pi : ℂ) * Complex.I) • TemperedDistribution.smulLeftCLM (CVec d)
        (fun ξ : Vec d => (⟪ξ,EuclideanSpace.single j 1⟫_ℝ : ℂ))
        ((𝓕 f : Lp (CVec d) 2 (volume : Measure (Vec d))) : 𝓢'(Vec d,CVec d))
  rw [← Lp.fourier_toTemperedDistribution_eq v,
      ← Lp.fourier_toTemperedDistribution_eq f, ← h]
  exact TemperedDistribution.fourier_lineDerivOp_eq _ _

end Distribution

#check @derivativeSymbol_norm_sum
#check @wholeSq_eq_gradient_energy
#check @torusSq_eq_gradient_energy_of_parseval
#check @witness_dissipation_of_spatial_identity
#check @wholeFourier_derivative_distribution

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
