import Spine.Bridges.O5_FourierDissipation
import Spine.Bridges.O5_DyadicSpectralVolume
import Spine.Bridges.O5_LayerCakeTransfer
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Native Euclidean Fourier splitting

Work with the actual complex vector L² transform used by wholeSq.
The two cutoff spectra are the complementary indicator restrictions
of the original spectrum. Their inverse Plancherel transforms sum
to the original complexified field.

For a finite-volume low-frequency set the low spectrum is in L¹.
Identify its L² inverse a.e. with the absolutely convergent inverse
Fourier integral, by the pinned tempered-distribution compatibility,
Fourier Fubini and uniqueness against real compact smooth scalar
tests. The low part is bounded by the actual spectral L¹ integral.
The high part has exactly the complementary spectral L² energy.

This is source preparation. The weighted low-frequency Cauchy--Schwarz
handoff to the uniform Sobolev constant, periodic inverse synthesis,
and native compiler verification remain separate.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal Topology SchwartzMap FourierTransform InnerProductSpace RealInnerProductSpace ContDiff
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

abbrev SplitSpectrum (d : ℕ) :=
  Lp (CVec d) 2 (volume : Measure (Vec d))

/-- The actual inverse Fourier integral of an integrable vector
spectrum is continuous, using mathlib's L¹ inverse transform. -/
theorem inverseFourierIntegral_continuous (d : ℕ)
    (F : Vec d → CVec d) (hF : Integrable F volume) :
    Continuous (𝓕⁻ F) := by
  let h := memLp_one_iff_integrable.mpr hF
  rw [← Real.Lp.fourierTransformInv_toLp h]
  exact (Real.Lp.fourierTransformInv h.toLp).continuous

/-- Bilinear inverse Fourier symmetry for an L¹ scalar test and
an L¹ vector spectrum. Unlike the Schwartz-only identity, the
spectrum need not be smooth. -/
theorem inverseFourierIntegral_pairing (d : ℕ)
    (φ : Vec d → ℂ) (F : Vec d → CVec d)
    (hφ : Integrable φ volume) (hF : Integrable F volume) :
    (∫ ξ, (𝓕⁻ φ) ξ • F ξ) = ∫ x, φ x • (𝓕⁻ F) x := by
  let L : Vec d →ₗ[ℝ] Vec d →ₗ[ℝ] ℝ := -(innerₗ (Vec d))
  have hL : Continuous (fun z : Vec d × Vec d => L z.1 z.2) := by
    change Continuous (fun z : Vec d × Vec d => -⟪z.1,z.2⟫_ℝ)
    exact continuous_inner.neg
  have hflip : L.flip = L := by
    ext x y
    change -⟪y,x⟫_ℝ = -⟪x,y⟫_ℝ
    rw [real_inner_comm]
  have H := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure (Vec d))) (ν := (volume : Measure (Vec d)))
    (L := L) Real.continuous_fourierChar hL hφ hF
  rw [hflip] at H
  exact H

/-- Compatibility on L¹ intersect L², derived from the genuine
distributional inverse transform. The pointwise integral and
the Hilbert equivalence class are not identified definitionally. -/
theorem inversePlancherel_ae_of_integrable (d : ℕ) (F : SplitSpectrum d)
    (hF : Integrable (fun ξ => F ξ) volume) :
    (fun x => (𝓕⁻ F : SplitSpectrum d) x) =ᵐ[volume]
      (𝓕⁻ (fun ξ => F ξ)) := by
  let G : SplitSpectrum d := 𝓕⁻ F
  let H : Vec d → CVec d := 𝓕⁻ (fun ξ => F ξ)
  have hH : Continuous H := inverseFourierIntegral_continuous d _ hF
  apply ae_eq_of_integral_contDiff_smul_eq
    (G.memLp.locallyIntegrable (by norm_num)) hH.locallyIntegrable
  intro φ hφ hc
  have hcc : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) :=
    Complex.ofRealCLM.contDiff.comp hφ
  let ψ : 𝓢(Vec d,ℂ) := hcc.toSchwartzMap hs
  have hD := congrArg (fun T : 𝓢'(Vec d,CVec d) => T ψ)
    (Lp.fourierInv_toTemperedDistribution_eq F)
  rw [TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply,Lp.toTemperedDistribution_apply] at hD
  have hpair := inverseFourierIntegral_pairing d (ψ : Vec d → ℂ)
    (fun ξ => F ξ) ψ.integrable hF
  have hpair' :
      (∫ ξ, (𝓕⁻ ψ) ξ • F ξ) = ∫ x, ψ x • H x := by
    rw [SchwartzMap.fourierInv_coe]
    exact hpair
  have he := hD.symm.trans hpair'
  calc
    (∫ x, φ x • G x) = ∫ x, ψ x • G x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change φ x • G x = (φ x : ℂ) • G x
        exact RCLike.real_smul_eq_coe_smul (K:=ℂ) _ _
    _ = ∫ x, ψ x • H x := he
    _ = ∫ x, φ x • H x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change (φ x : ℂ) • H x = φ x • H x
        exact (RCLike.real_smul_eq_coe_smul (K:=ℂ) _ _).symm

/-- The inverse Fourier integral has the unit-character L¹ bound. -/
theorem inverseFourierIntegral_norm_le (d : ℕ)
    (F : Vec d → CVec d) (x : Vec d) :
    ‖(𝓕⁻ F) x‖ ≤ ∫ ξ, ‖F ξ‖ := by
  rw [Real.fourierInv_eq]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Circle.norm_smul])

def spectrumPart (d : ℕ) (F : SplitSpectrum d)
    (S : Set (Vec d)) (hS : MeasurableSet S) : SplitSpectrum d :=
  (F.memLp.indicator hS).toLp (S.indicator (fun ξ => F ξ))

theorem spectrumPart_ae (d : ℕ) (F : SplitSpectrum d)
    (S : Set (Vec d)) (hS : MeasurableSet S) :
    (fun ξ => spectrumPart d F S hS ξ) =ᵐ[volume]
      S.indicator (fun ξ => F ξ) :=
  MemLp.coeFn_toLp _

theorem spectrumPart_add_compl (d : ℕ) (F : SplitSpectrum d)
    (S : Set (Vec d)) (hS : MeasurableSet S) :
    spectrumPart d F S hS + spectrumPart d F Sᶜ hS.compl = F := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (spectrumPart d F S hS)
    (spectrumPart d F Sᶜ hS.compl),spectrumPart_ae d F S hS,
    spectrumPart_ae d F Sᶜ hS.compl] with ξ h₀ h₁ h₂
  rw [h₀,Pi.add_apply,h₁,h₂]
  by_cases hx : ξ ∈ S <;> simp [hx]

theorem spectrumPart_integrable (d : ℕ) (F : SplitSpectrum d)
    (S : Set (Vec d)) (hS : MeasurableSet S)
    (hfin : (volume : Measure (Vec d)) S < ⊤) :
    Integrable (fun ξ => spectrumPart d F S hS ξ) volume := by
  letI : IsFiniteMeasure ((volume : Measure (Vec d)).restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  have h1 : MemLp (fun ξ => F ξ) 1 ((volume : Measure (Vec d)).restrict S) :=
    (F.memLp.restrict S).mono_exponent (by norm_num)
  exact (memLp_one_iff_integrable.mp
    ((memLp_indicator_iff_restrict hS).mpr h1)).congr
      (spectrumPart_ae d F S hS).symm

/-- Exact cutoff energy. This is an ENNReal equality and does not
replace the high spectrum by a bound on a different norm. -/
theorem spectrumPart_energy (d : ℕ) (F : SplitSpectrum d)
    (S : Set (Vec d)) (hS : MeasurableSet S) :
    ENNReal.ofReal (‖spectrumPart d F S hS‖^2) =
      ∫⁻ ξ in S, ENNReal.ofReal (‖F ξ‖^2) := by
  rw [← lp2_sq_lintegral volume (spectrumPart d F S hS),
    ← lintegral_indicator hS]
  apply lintegral_congr_ae
  filter_upwards [spectrumPart_ae d F S hS] with ξ hξ
  rw [hξ]
  by_cases hx : ξ ∈ S <;> simp [hx]

def inversePart (d : ℕ) (F : SplitSpectrum d)
    (S : Set (Vec d)) (hS : MeasurableSet S) : SplitSpectrum d :=
  𝓕⁻ (spectrumPart d F S hS)

theorem inversePart_add_compl (d : ℕ) (F : SplitSpectrum d)
    (S : Set (Vec d)) (hS : MeasurableSet S) :
    inversePart d F S hS + inversePart d F Sᶜ hS.compl = 𝓕⁻ F := by
  unfold inversePart
  rw [← fourierInv_add,spectrumPart_add_compl]

theorem inversePart_energy (d : ℕ) (F : SplitSpectrum d)
    (S : Set (Vec d)) (hS : MeasurableSet S) :
    ENNReal.ofReal (‖inversePart d F S hS‖^2) =
      ∫⁻ ξ in S, ENNReal.ofReal (‖F ξ‖^2) := by
  unfold inversePart
  change ENNReal.ofReal (‖(Lp.fourierTransformₗᵢ (Vec d) (CVec d)).symm
    (spectrumPart d F S hS)‖^2) = _
  rw [LinearIsometryEquiv.norm_map,spectrumPart_energy]

/-- The actual low-frequency L² inverse is bounded a.e. by its
spectral L¹ integral on the same cutoff set. -/
theorem inversePart_low_bound (d : ℕ) (F : SplitSpectrum d)
    (S : Set (Vec d)) (hS : MeasurableSet S)
    (hfin : (volume : Measure (Vec d)) S < ⊤) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), ‖inversePart d F S hS x‖ ≤
      ∫ ξ in S, ‖F ξ‖ := by
  let G := spectrumPart d F S hS
  have hG := spectrumPart_integrable d F S hS hfin
  have he : (∫ ξ, ‖G ξ‖) = ∫ ξ in S, ‖F ξ‖ := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [spectrumPart_ae d F S hS] with ξ hξ
    change G ξ = _ at hξ
    rw [hξ]
    by_cases hx : ξ ∈ S <;> simp [hx]
  filter_upwards [inversePlancherel_ae_of_integrable d G hG] with x hx
  change ‖(𝓕⁻ G : SplitSpectrum d) x‖ ≤ _
  rw [hx,← he]
  exact inverseFourierIntegral_norm_le d _ x

def wholeLowBall (d : ℕ) (R : ℝ) : Set (Vec d) :=
  {ξ | 2*Real.pi*‖ξ‖ ≤ R}

theorem wholeLowBall_measurable (d : ℕ) (R : ℝ) :
    MeasurableSet (wholeLowBall d R) :=
  measurableSet_le (by fun_prop) measurable_const

theorem wholeLowBall_finiteVolume (d : ℕ) (R : ℝ) :
    (volume : Measure (Vec d)) (wholeLowBall d R) < ⊤ := by
  have hπ : 0 < 2*Real.pi := by positivity
  have he : wholeLowBall d R = Metric.closedBall 0 (R/(2*Real.pi)) := by
    ext ξ
    change (2*Real.pi*‖ξ‖ ≤ R) ↔ _
    rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ hπ,mul_comm]
  rw [he]
  exact isCompact_closedBall.measure_lt_top

/-- The concrete MMSM low/high decomposition for every native real
energy field. Both outputs are actual complex physical L² fields.
No Schwartz or pointwise representative hypothesis on u is imposed. -/
theorem GGH_EUCLIDEAN_FOURIER_SPLIT (d : ℕ) (u : Field (euclidean d))
    (R : ℝ) :
    ∃ lo hi : SplitSpectrum d,
      lo+hi = (complexify d).compLp u ∧
      (∀ᵐ x ∂(volume : Measure (Vec d)), ‖lo x‖ ≤
        ∫ ξ in wholeLowBall d R, ‖wholeFourier d u ξ‖) ∧
      ENNReal.ofReal (‖hi‖^2) =
        ∫⁻ ξ in {ξ : Vec d | R < 2*Real.pi*‖ξ‖},
          ENNReal.ofReal (‖wholeFourier d u ξ‖^2) := by
  let F := wholeFourier d u
  let S := wholeLowBall d R
  let hS := wholeLowBall_measurable d R
  refine ⟨inversePart d F S hS,inversePart d F Sᶜ hS.compl,?_,?_,?_⟩
  · rw [inversePart_add_compl]
    change (Lp.fourierTransformₗᵢ (Vec d) (CVec d)).symm
      ((Lp.fourierTransformₗᵢ (Vec d) (CVec d)) ((complexify d).compLp u)) = _
    exact LinearIsometryEquiv.symm_apply_apply _ _
  · exact inversePart_low_bound d F S hS (wholeLowBall_finiteVolume d R)
  · rw [inversePart_energy]
    congr 1
    ext ξ
    simp [S,wholeLowBall,not_le]

#check @inversePlancherel_ae_of_integrable
#check @inversePart_low_bound
#check @inversePart_energy
#check @GGH_EUCLIDEAN_FOURIER_SPLIT

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
