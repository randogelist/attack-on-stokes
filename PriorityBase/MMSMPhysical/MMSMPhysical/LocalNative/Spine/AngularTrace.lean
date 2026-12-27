import MMSMPhysical.LocalNative.Spine.Spectrum
import Spine.Bridges.EuclideanSobolev

/-!
Native whole-space charge, including the dilation from cycles to angular
frequency. The assumptions use the distributional divergence and the
first diagonal derivative test of EuclideanSobolev, not a spectral
reconstruction or an existence assumption.
-/

noncomputable section
open ModifiedNSE MeasureTheory Filter
open scoped ENNReal ComplexConjugate FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative

namespace Angular
open AttackOnStokes.Bridges.EuclideanSobolev
variable {d : ℕ}

def input (v : Euclidean.Field d) (h : Euclidean.FiniteSlice v) : Field d :=
  fun i => (h i).toLp (Euclidean.vectorComponent v i)

def first (v : Euclidean.Field d) (h : Euclidean.FiniteSlice v) : Prop :=
  ∀ i, MemLp (fun k : Space d => (k i : ℂ) * fourierField (input v h) i k) 2 volume

theorem reality (v : Euclidean.Field d) (h : Euclidean.FiniteSlice v) :
    Hermitian (fourierField (input v h)) := by
  apply (real_fourier_iff _).mp
  intro j
  change ∀ᵐ z ∂volume, conj (((h j).toLp _ : Scalar d) z) = ((h j).toLp _ : Scalar d) z
  filter_upwards [(h j).coeFn_toLp] with z hz
  rw [hz]
  simp [Euclidean.vectorComponent]

private theorem scale_ae {p : Space d → Prop} (hp : ∀ᵐ z ∂volume, p z) :
    ∀ᵐ z ∂(angular d).μ, p ((2 * Real.pi)⁻¹ • z) := by
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc : c ≠ 0 := by unfold c; positivity
  have hm : Measurable (fun z : Space d => c • z) := (continuous_id.const_smul c).measurable
  apply Measure.ae_smul_measure _ (ENNReal.ofReal (Euclidean.inverseVolumeFactor d))
  apply ae_of_ae_map hm.aemeasurable
  rw [Measure.map_addHaar_smul volume hc]
  exact Measure.ae_smul_measure hp _

theorem compatible (hd : 2 ≤ d) (v : Euclidean.Field d) (h : Euclidean.FiniteSlice v)
    (hD : divergence (input v h) = 0) (h₁ : first v h) :
    ∀ᵐ z ∂(angular d).μ,
      (∀ j, angularCoeff v h (-z) j = conj (angularCoeff v h z j)) ∧
      (∑ j, (z j : ℂ) * angularCoeff v h z j) = 0 ∧
      (‖z‖ = 0 → angularCoeff v h z = 0) := by
  have ht := (divergence_fourier_iff_of_coordinate_mem (input v h) h₁).mp hD
  have hr : ∀ᵐ k ∂volume, ∀ j, conj (fourierField (input v h) j (-k)) =
      fourierField (input v h) j k := ae_all_iff.mpr (reality v h)
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc : c ≠ 0 := by unfold c; positivity
  filter_upwards [scale_ae hr, scale_ae ht] with z hz hz'
  refine ⟨fun j => ?_,?_,fun he => ?_⟩
  · have eq : conj (Euclidean.angularFourier v h (-z) j) = Euclidean.angularFourier v h z j := by
      unfold Euclidean.angularFourier
      rw [smul_neg]
      exact hz j
    have eq' : Euclidean.angularFourier v h (-z) j = conj (Euclidean.angularFourier v h z j) := by
      simpa using congrArg (fun w : ℂ => conj w) eq
    change Real.sqrt (‖-z‖ ^ (d - 1)) • Euclidean.angularFourier v h (-z) j =
      conj (Real.sqrt (‖z‖ ^ (d - 1)) • Euclidean.angularFourier v h z j)
    rw [norm_neg, eq']
    simp [Complex.real_smul]
  · have ht' : (∑ j : Fin d, (z j : ℂ) * Euclidean.angularFourier v h z j) = 0 := by
      refine (mul_eq_zero.mp (show (c : ℂ) *
        (∑ j : Fin d, (z j : ℂ) * Euclidean.angularFourier v h z j) = 0 from ?_)).resolve_left
        (by exact_mod_cast hc)
      change (∑ j : Fin d, (((c • z) j : ℝ) : ℂ) * Euclidean.angularFourier v h z j) = 0 at hz'
      simpa only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
        Finset.mul_sum] using hz'
    calc
      _ = (Real.sqrt (‖z‖ ^ (d - 1)) : ℂ) *
            ∑ j : Fin d, (z j : ℂ) * Euclidean.angularFourier v h z j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change (z j : ℂ) * (Real.sqrt (‖z‖ ^ (d-1)) • Euclidean.angularFourier v h z j) = _
        rw [Complex.real_smul, mul_left_comm]
      _ = 0 := by rw [ht', mul_zero]
  · have hpos : d - 1 ≠ 0 := by omega
    simp [angularCoeff, weighted, he, zero_pow hpos]

theorem mass (v : Euclidean.Field d) (h : Euclidean.FiniteSlice v) :
    (∫⁻ z, ENNReal.ofReal (‖angularCoeff v h z‖ ^ 2) ∂(angular d).μ) =
      Euclidean.fieldCharge v := by
  change (∫⁻ z, ENNReal.ofReal (‖angularCoeff v h z‖ ^ 2)
    ∂(ENNReal.ofReal (Euclidean.inverseVolumeFactor d) • volume)) = _
  rw [lintegral_smul_measure, smul_eq_mul, Euclidean.fieldCharge_of_finite v h]
  unfold Euclidean.spectralCharge Euclidean.spectralMoment
  congr 1
  apply lintegral_congr
  intro z
  have hp : 0 ≤ ‖z‖ ^ (d - 1) := pow_nonneg (norm_nonneg _) _
  rw [angularCoeff, weighted_sq hp, ENNReal.ofReal_mul hp,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

theorem mem (v : Euclidean.Field d) (h : Euclidean.FiniteSlice v)
    (hf : Euclidean.fieldCharge v < ⊤) : MemLp (angularCoeff v h) 2 (angular d).μ := by
  have hm : Measurable (angularCoeff v h) := by
    unfold angularCoeff weighted
    have hρ : Measurable (fun z : Space d => Real.sqrt (‖z‖ ^ (d - 1))) := by fun_prop
    apply hρ.smul
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply measurable_pi_lambda
    intro j
    exact (Lp.stronglyMeasurable (fourierField (input v h) j)).measurable.comp
      (continuous_id.const_smul ((2 * Real.pi)⁻¹ : ℝ)).measurable
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  have hnonneg : ∀ᵐ z ∂(angular d).μ, 0 ≤ ‖angularCoeff v h z‖ ^ 2 :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  apply (hasFiniteIntegral_iff_ofReal hnonneg).mpr
  rw [mass v h]
  exact hf

/-- The nonzero branch of the carrier encoder is justified by finite
charge, distributional divergence zero and the diagonal L² test. -/
theorem native (hd : 2 ≤ d) (v : Euclidean.Field d) (h : Euclidean.FiniteSlice v)
    (hf : Euclidean.fieldCharge v < ⊤)
    (hD : divergence (input v h) = 0) (h₁ : first v h) :
    (angularLift v).val =ᵐ[(angular d).μ] angularCoeff v h ∧
    ENNReal.ofReal (‖angularLift v‖ ^ 2) = Euclidean.fieldCharge v := by
  let M := angular d
  let x := (mem v h hf).toLp (angularCoeff v h)
  have he : x =ᵐ[M.μ] angularCoeff v h := (mem v h hf).coeFn_toLp
  have hg : M.good x := by
    unfold Chart.good
    filter_upwards [he, M.reflect he, compatible hd v h hD h₁] with z hz hn hc
    rw [hz, hn]
    exact hc
  let y : M.X := ⟨x,hg⟩
  rw [angularLift, dif_pos h, M.encode_eq _ y he]
  refine ⟨he,?_⟩
  rw [M.mass, ← mass v h]
  exact lintegral_congr_ae (he.mono fun z hz => by change ENNReal.ofReal (‖x z‖ ^ 2) = _; rw [hz])

end Angular
end MMSMPhysical.LocalNative
end
