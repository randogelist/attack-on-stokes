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

/-- Scalar Parseval summed over the actual physical vector
components, in the original normalized product Haar measure. -/
theorem torusFourier_parseval (d : ℕ) (a : Field (periodic d)) :
    (∑' k : Fin d → ℤ, ENNReal.ofReal (‖torusFourier d a k‖^2)) =
      ENNReal.ofReal (‖a‖^2) := by
  classical
  let μ := (periodic d).μ
  letI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin d =>
      (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ)))))
    infer_instance
  let b (i : Fin d) : Lp ℂ 2 μ :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)).compLp a
  have hb (i : Fin d) : ∀ᵐ x ∂μ, b i x = (a x i : ℂ) :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)).coeFn_compLp a
  have ha1 : Integrable (fun x => a x) μ :=
    memLp_one_iff_integrable.mp (a.memLp.mono_exponent (by norm_num))
  have hcoef (i : Fin d) (k : Fin d → ℤ) :
      UnitAddTorus.mFourierCoeff (fun x => b i x) k = torusFourier d a k i := by
    let L : CVec d →L[ℂ] ℂ := EuclideanSpace.proj i
    let F (x : UnitAddTorus (Fin d)) : CVec d :=
      UnitAddTorus.mFourier (-k) x • complexify d (a x)
    have hF : Integrable F μ := by
      apply ha1.norm.mono'
      · exact (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.smul
          ((complexify d).continuous.comp_aestronglyMeasurable a.aestronglyMeasurable)
      · apply Eventually.of_forall
        intro x
        have hK := (UnitAddTorus.mFourier (-k)).norm_coe_le_norm x
        rw [UnitAddTorus.mFourier_norm] at hK
        change ‖UnitAddTorus.mFourier (-k) x • complexify d (a x)‖ ≤ ‖a x‖
        rw [norm_smul,complexify_norm_eq]
        exact mul_le_of_le_one_left (norm_nonneg _) hK
    change (∫ x, UnitAddTorus.mFourier (-k) x • b i x ∂μ) =
      L (∫ x, F x ∂μ)
    rw [← L.integral_comp_comm hF]
    apply integral_congr_ae
    filter_upwards [hb i] with x hx
    simp [F,L,hx,complexify_coordinate]
  have hscalar (i : Fin d) :
      (∑' k : Fin d → ℤ, ENNReal.ofReal (‖torusFourier d a k i‖^2)) =
        ∫⁻ x, ENNReal.ofReal (‖b i x‖^2) ∂μ := by
    have H := UnitAddTorus.hasSum_sq_mFourierCoeff (b i)
    simp_rw [← hcoef i]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) H.summable,
      H.tsum_eq]
    exact ofReal_integral_eq_lintegral_ofReal
      ((b i).memLp.norm.integrable_sq) (Eventually.of_forall fun _ => sq_nonneg _)
  have hAll : ∀ᵐ x ∂μ, ∀ i, b i x = (a x i : ℂ) := ae_all_iff.mpr hb
  calc
    _ = ∑' k : Fin d → ℤ, ∑ i : Fin d,
        ENNReal.ofReal (‖torusFourier d a k i‖^2) := by
      apply tsum_congr
      intro k
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℂ),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    _ = ∑ i : Fin d, ∑' k : Fin d → ℤ,
        ENNReal.ofReal (‖torusFourier d a k i‖^2) := by
      simpa only [tsum_fintype] using
        (ENNReal.tsum_comm (f:=fun (k : Fin d → ℤ) (i : Fin d) =>
          ENNReal.ofReal (‖torusFourier d a k i‖^2)))
    _ = ∑ i : Fin d, ∫⁻ x, ENNReal.ofReal (‖b i x‖^2) ∂μ := by
      simp_rw [hscalar]
    _ = ∫⁻ x, ∑ i : Fin d, ENNReal.ofReal (‖b i x‖^2) ∂μ := by
      symm
      exact lintegral_finsetSum' _ (fun i _ =>
        ((b i).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal)
    _ = ∫⁻ x, ENNReal.ofReal (‖a x‖^2) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hAll] with x hx
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ)]
      simp_rw [hx, Complex.norm_real]
    _ = _ := lp2_sq_lintegral μ a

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

theorem torusSq_eq_gradient_energy (d : ℕ)
    (u : Field (periodic d)) (g : Fin d → Field (periodic d))
    (h : ∀ j k, torusFourier d (g j) k =
      derivativeSymbol d j (latticeVector d k) • torusFourier d u k) :
    torusSq d 2 u = ∑ j, ENNReal.ofReal (‖g j‖^2) :=
  torusSq_eq_gradient_energy_of_parseval d u g (torusFourier_parseval d) h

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

/-- Recover the a.e. physical Fourier symbol from equality of
tempered distributions. Both sides are locally integrable: the
linear symbol is bounded on each compact set. -/
theorem wholeFourier_derivative_ae
    (d : ℕ) (j : Fin d) (u g : Field (euclidean d))
    (h : ∂_{EuclideanSpace.single j (1:ℝ)}
        (((complexify d).compLp u : Lp (CVec d) 2 (volume : Measure (Vec d))) :
          𝓢'(Vec d,CVec d)) =
        (((complexify d).compLp g : Lp (CVec d) 2 (volume : Measure (Vec d))) :
          𝓢'(Vec d,CVec d))) :
    ∀ᵐ ξ ∂(volume : Measure (Vec d)),
      wholeFourier d g ξ = derivativeSymbol d j ξ • wholeFourier d u ξ := by
  let μ := (volume : Measure (Vec d))
  let F := wholeFourier d u
  let G := wholeFourier d g
  let σ := derivativeSymbol d j
  have hc : Continuous σ := by
    unfold σ derivativeSymbol
    fun_prop
  have hFlocal : LocallyIntegrable (fun ξ => F ξ) μ :=
    F.memLp.locallyIntegrable (by norm_num)
  have hσlocal : LocallyIntegrable (fun ξ => σ ξ • F ξ) μ := by
    rw [locallyIntegrable_iff]
    intro K hK
    exact (hFlocal.integrableOn_isCompact hK).continuousOn_smul hc.continuousOn hK
  have hpoly : σ.HasTemperateGrowth := by
    unfold σ derivativeSymbol
    fun_prop
  have hcoordinate :
      (fun ξ : Vec d => (⟪ξ,EuclideanSpace.single j 1⟫_ℝ : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hσ : σ = (2 * (Real.pi : ℂ) * Complex.I) •
      (fun ξ : Vec d => (⟪ξ,EuclideanSpace.single j 1⟫_ℝ : ℂ)) := by
    funext ξ
    simp [σ,derivativeSymbol,EuclideanSpace.inner_single_right,smul_eq_mul]
    <;> ring
  have hD := wholeFourier_derivative_distribution d j u g h
  change (G : 𝓢'(Vec d,CVec d)) = _ at hD
  rw [← TemperedDistribution.smulLeftCLM_smul hcoordinate,
    ← hσ] at hD
  apply ae_eq_of_integral_contDiff_smul_eq
    (G.memLp.locallyIntegrable (by norm_num)) hσlocal
  intro φ hφ hcompact
  have hcc : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hcompact.comp_left rfl
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let test := hcc.toSchwartzMap hs
  have H := congrArg (fun T : 𝓢'(Vec d,CVec d) => T test) hD
  simp only [Lp.toTemperedDistribution_apply,TemperedDistribution.smulLeftCLM_apply_apply,
    SchwartzMap.smulLeftCLM_apply_apply hpoly] at H
  calc
    (∫ ξ, φ ξ • G ξ ∂μ) = ∫ ξ, test ξ • G ξ ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ξ => by
        change φ ξ • G ξ = (φ ξ : ℂ) • G ξ
        exact RCLike.real_smul_eq_coe_smul (K:=ℂ) _ _
    _ = ∫ ξ, (σ ξ • test ξ) • F ξ ∂μ := H
    _ = ∫ ξ, φ ξ • (σ ξ • F ξ) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ξ => by
        change (σ ξ * (φ ξ : ℂ)) • F ξ = φ ξ • (σ ξ • F ξ)
        rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul,mul_comm]

/-- Whole-space Plancherel dissipation from the actual distributional
gradient relation, rather than a separately postulated norm equality. -/
theorem wholeSq_eq_distributional_gradient (d : ℕ)
    (u : Field (euclidean d)) (g : Fin d → Field (euclidean d))
    (h : ∀ j, ∂_{EuclideanSpace.single j (1:ℝ)}
        (((complexify d).compLp u : Lp (CVec d) 2 (volume : Measure (Vec d))) :
          𝓢'(Vec d,CVec d)) =
        (((complexify d).compLp (g j) : Lp (CVec d) 2 (volume : Measure (Vec d))) :
          𝓢'(Vec d,CVec d))) :
    wholeSq d 2 u = ∑ j, ENNReal.ofReal (‖g j‖^2) :=
  wholeSq_eq_gradient_energy d u g
    (fun j => wholeFourier_derivative_ae d j u (g j) (h j))

end Distribution

#check @wholeSq_eq_distributional_gradient
#check @torusFourier_parseval
#check @torusSq_eq_gradient_energy
#check @derivativeSymbol_norm_sum
#check @wholeSq_eq_gradient_energy
#check @torusSq_eq_gradient_energy_of_parseval
#check @witness_dissipation_of_spatial_identity
#check @wholeFourier_derivative_distribution

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
