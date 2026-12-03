import MeasuremanContinuation
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import SingularClosure.PhysicalNSEIdentity
import SingularClosure.SobolevFourierConstraints

open Filter MeasureTheory Set SingularClosure
open scoped ENNReal Topology

namespace Measureman

/-- The native smooth T³ convection plus pressure gradient has the
Leray-projected full convolution coefficients. -/
theorem torus_projectedTransport_coeff (c : TorusSobolev 0)
    (hc : ∀ s : ℕ, Memℓp (sobolevWeightedCoeff s c.val) 2)
    (hreal : SpectralReality c.val) (hsol : SpectralSolenoidal c.val) :
    datumFourierCoeff
        (convection (smoothFourierSynthesis c.val) + SingularClosure.gradient (fullTransportPressure c)) =
      fun k => coefficientLeray k (fullTransportCoefficients c k) := by
  have hvelocity := smoothFourierSynthesis_contDiff c.val (ALL_SOBOLEV_IMP_RAPID_SCALAR c.val hc)
  have hconv := (convection_contDiff _ hvelocity).continuous
  have hgradient : Continuous (SingularClosure.gradient (fullTransportPressure c)) := by
    change Continuous (SingularClosure.gradient (infiniteTransportPressure (fullTransportCoefficients c)))
    rw [infiniteTransportPressure_gradient _ (divergenceTransport_rapid c hc hreal hsol)]
    exact (smoothFourierSynthesis_contDiff _
      (infinitePressureGradient_rapid _ (divergenceTransport_rapid c hc hreal hsol))).continuous
  rw [datumFourierCoeff_add _ _ hconv hgradient,
    smoothFourierSynthesis_convection_coeff c hc hreal hsol,
    fullTransportPressure_gradient_coeff c hc hreal hsol]
  funext k i
  simp only [Pi.add_apply]
  ring

set_option maxHeartbeats 1000000 in
/-- The native projected T³ coefficient forcing is continuous on H⁰. -/
theorem continuous_torus_projectedTransport (k : Frequency) (i : Fin 3) :
    Continuous (fun c : TorusSobolev 0 =>
      coefficientLeray k (fullTransportCoefficients c k) i) := by
  have hdiag : Continuous (fun c : TorusSobolev 0 => (c, c)) :=
    continuous_id.prodMk continuous_id
  have hc (j : Fin 3) : Continuous (fun c : TorusSobolev 0 =>
      fullTransportCoefficients c k j) := by
    simpa only [Function.comp_def, fullTransportCoefficients] using
      (divergenceTransportCoefficient_continuous k j).comp hdiag
  by_cases hk : k = 0
  · simpa only [coefficientLeray, if_pos hk] using hc i
  · simp only [coefficientLeray, if_neg hk]
    have hs : Continuous (fun c : TorusSobolev 0 =>
        ∑ j : Fin 3, (k j : ℂ) * fullTransportCoefficients c k j) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (hc j)
    exact (hc i).sub ((continuous_const.mul hs).div_const _)

/-- The native T³ smooth coefficient equation satisfies Duhamel on
every closed interval where its interior equation holds. -/
theorem torus_duhamel_of_fullFourierRhs {ν start finish : ℝ} (htime : start ≤ finish)
    {c : ℝ → TorusSobolev 0} (hc : ContinuousOn c (Icc start finish))
    (k : Frequency) (i : Fin 3)
    (hode : ∀ t ∈ Ioo start finish,
      HasDerivAt (fun τ => (c τ).val k i) (fullFourierRhs ν (c t) k i) t) :
    let q := ν * (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ)
    (c finish).val k i = Real.exp (q * (start - finish)) • (c start).val k i +
      ∫ τ in start..finish, Real.exp (q * (τ - finish)) •
        (-coefficientLeray k (fullTransportCoefficients (c τ) k) i) := by
  apply heatMode_duhamel htime
    ((torusSobolevH0Coeff_continuous k i).comp_continuousOn hc)
    (((continuous_torus_projectedTransport k i).comp_continuousOn hc).neg)
  intro t ht
  have heq : fullFourierRhs ν (c t) k i =
      -coefficientLeray k (fullTransportCoefficients (c t) k) i -
        (ν * (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ)) • (c t).val k i := by
    unfold fullFourierRhs fullTransportCoefficients
    rw [Complex.real_smul]
    ring
  exact heq ▸ hode t ht

/-- The nonzero native T³ Leray coefficient is the orthogonal
projection perpendicular to the integer frequency vector. -/
theorem torus_coefficientLeray_eq_orthogonal
    (k : Frequency) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    let ξ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (fun j => (k j : ℂ))
    WithLp.toLp 2 (coefficientLeray k v) =
      (Submodule.span ℂ {ξ})ᗮ.starProjection (WithLp.toLp 2 v) := by
  let ξ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (fun j => (k j : ℂ))
  let V : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 v
  let K := Submodule.span ℂ {ξ}
  have hinner : inner ℂ ξ V = ∑ j : Fin 3, (k j : ℂ) * v j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [ξ, V, dotProduct, mul_comm]
  have hnorm : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin 3, (k j : ℂ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ξ, Complex.norm_intCast, sq_abs]
    push_cast
    simp
  have hp := Submodule.starProjection_singleton ℂ (v := ξ) V
  have hp' : K.starProjection V =
      ((∑ j : Fin 3, (k j : ℂ) * v j) / (∑ j : Fin 3, (k j : ℂ) ^ 2)) • ξ := by
    rw [← hinner, ← hnorm]
    exact hp
  have hsplit : Kᗮ.starProjection V = V - K.starProjection V := by
    have hh := K.starProjection_add_starProjection_orthogonal V
    calc
      _ = (K.starProjection V + Kᗮ.starProjection V) - K.starProjection V := by abel
      _ = _ := by rw [hh]
  change WithLp.toLp 2 (coefficientLeray k v) = Kᗮ.starProjection V
  rw [hsplit, hp']
  ext j
  simp only [coefficientLeray, if_neg hk, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ξ, V]
  rw [div_mul_eq_mul_div, mul_comm (∑ j : Fin 3, (k j : ℂ) * v j)]

/-- The native Leray multiplier is contractive in the Euclidean
coefficient norm, including the zero-mode convention. -/
theorem norm_torus_coefficientLeray_le (k : Frequency) (v : Fin 3 → ℂ) :
    ‖(WithLp.toLp 2 (coefficientLeray k v) : EuclideanSpace ℂ (Fin 3))‖ ≤
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3))‖ := by
  by_cases hk : k = 0
  · simp [coefficientLeray, hk]
  · rw [torus_coefficientLeray_eq_orthogonal k hk v]
    exact Submodule.norm_starProjection_apply_le _ _

private theorem torus_amplitude_sq_summable (c : TorusSobolev 0) :
    Summable (fun p : Frequency =>
      ‖(WithLp.toLp 2 (c.val p) : EuclideanSpace ℂ (Fin 3))‖ ^ 2) := by
  have hc (j : Fin 3) : Summable (fun p : Frequency => ‖c.val p j‖ ^ 2) := by
    have hh := (lp.memℓp (sobolevComponentSequence c j)).summable
      (by norm_num : 0 < (2 : ENNReal).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, sobolevComponentSequence_apply] using hh
  simpa only [EuclideanSpace.norm_sq_eq] using
    (summable_sum (s := Finset.univ) (fun j _ => hc j))

/-- The nonnegative convolution of two native H⁰ amplitudes is
summable at each output frequency. -/
theorem torus_amplitude_convolution_summable (c d : TorusSobolev 0) (k : Frequency) :
    Summable (fun p : Frequency => ‖(WithLp.toLp 2 (c.val p) : EuclideanSpace ℂ (Fin 3))‖ *
      ‖(WithLp.toLp 2 (d.val (k - p)) : EuclideanSpace ℂ (Fin 3))‖) := by
  let a (p : Frequency) := ‖(WithLp.toLp 2 (c.val p) : EuclideanSpace ℂ (Fin 3))‖
  let b (p : Frequency) := ‖(WithLp.toLp 2 (d.val (k - p)) : EuclideanSpace ℂ (Fin 3))‖
  have ha : Summable (fun p => a p ^ 2) := torus_amplitude_sq_summable c
  have hb : Summable (fun p => b p ^ 2) :=
    (torus_amplitude_sq_summable d).comp_injective (frequencyReflection k).injective
  exact Summable.of_nonneg_of_le (fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun p => by nlinarith [sq_nonneg (a p - b p)]) (ha.add hb)

/-- The native T³ tensor coefficient is bounded by the convolution
of the Euclidean vector amplitudes. -/
theorem torus_tensorCoefficient_le_amplitude (c d : TorusSobolev 0) (k : Frequency)
    (j i : Fin 3) :
    ‖fourierTensorCoefficient k j i c d‖ ≤
      ∑' p : Frequency, ‖(WithLp.toLp 2 (c.val p) : EuclideanSpace ℂ (Fin 3))‖ *
        ‖(WithLp.toLp 2 (d.val (k - p)) : EuclideanSpace ℂ (Fin 3))‖ := by
  have hs := fourierTensorCoefficient_summable_norm k j i c d
  unfold fourierTensorCoefficient
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum ?_
    (torus_amplitude_convolution_summable c d k))
  intro p
  rw [norm_mul]
  exact mul_le_mul (PiLp.norm_apply_le (WithLp.toLp 2 (c.val p)) j)
    (PiLp.norm_apply_le (WithLp.toLp 2 (d.val (k - p))) i) (norm_nonneg _) (norm_nonneg _)

/-- The actual native T³ projected transport has one output-frequency
factor times the convolution of the velocity amplitudes. -/
theorem torus_projectedTransport_norm_le (c : TorusSobolev 0) (k : Frequency) :
    let ξ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (fun j => (k j : ℂ))
    ‖(WithLp.toLp 2 (coefficientLeray k (fullTransportCoefficients c k)) :
      EuclideanSpace ℂ (Fin 3))‖ ≤ (18 * Real.pi) * ‖ξ‖ *
        (∑' p : Frequency, ‖(WithLp.toLp 2 (c.val p) : EuclideanSpace ℂ (Fin 3))‖ *
          ‖(WithLp.toLp 2 (c.val (k - p)) : EuclideanSpace ℂ (Fin 3))‖) := by
  let ξ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (fun j => (k j : ℂ))
  let a (p : Frequency) := ‖(WithLp.toLp 2 (c.val p) : EuclideanSpace ℂ (Fin 3))‖
  let conv := ∑' p : Frequency, a p * a (k - p)
  let M := (2 * Real.pi * ‖ξ‖) * conv
  have hconv : 0 ≤ conv := tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc : 0 ≤ M := by dsimp [M]; positivity
  have hd (j : Fin 3) : ‖derivativeSymbol j k‖ ≤ 2 * Real.pi * ‖ξ‖ := by
    have hh := PiLp.norm_apply_le ξ j
    simp only [ξ, Complex.norm_intCast] at hh
    unfold derivativeSymbol
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hterm (j i : Fin 3) :
      ‖derivativeSymbol j k * fourierTensorCoefficient k j i c c‖ ≤ M := by
    rw [norm_mul]
    exact mul_le_mul (hd j) (torus_tensorCoefficient_le_amplitude c c k j i)
      (norm_nonneg _) (by positivity)
  have hcomp (i : Fin 3) : ‖fullTransportCoefficients c k i‖ ≤ 3 * M := by
    have hform : fullTransportCoefficients c k i =
        ∑ j : Fin 3, derivativeSymbol j k * fourierTensorCoefficient k j i c c :=
      divergenceTransportCoefficient_apply k i c c
    rw [hform]
    calc
      _ ≤ ∑ j : Fin 3, ‖derivativeSymbol j k * fourierTensorCoefficient k j i c c‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, M := Finset.sum_le_sum fun j _ => hterm j i
      _ = 3 * M := by simp
  have hvec :
      ‖(WithLp.toLp 2 (fullTransportCoefficients c k) : EuclideanSpace ℂ (Fin 3))‖ ≤ 9 * M := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _j : Fin 3, (3 * M) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) (hcomp j) _
      _ ≤ _ := by simp; nlinarith [sq_nonneg M]
  change ‖(WithLp.toLp 2 (coefficientLeray k (fullTransportCoefficients c k)) :
    EuclideanSpace ℂ (Fin 3))‖ ≤ (18 * Real.pi) * ‖ξ‖ * conv
  refine (norm_torus_coefficientLeray_le k _).trans (hvec.trans_eq ?_)
  dsimp [M]
  ring

noncomputable def torusVelocityCoeff (c : TorusSobolev 0) (k : Frequency) :
    EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (c.val k)

noncomputable def torusFrequencyNorm (k : Frequency) : ℝ :=
  ‖(WithLp.toLp 2 (fun j => (k j : ℂ)) : EuclideanSpace ℂ (Fin 3))‖

noncomputable def torusTransportForcing (c : TorusSobolev 0) (k : Frequency) :
    EuclideanSpace ℂ (Fin 3) :=
  -(WithLp.toLp 2 (coefficientLeray k (fullTransportCoefficients c k)))

theorem torusFrequencyNorm_sq (k : Frequency) :
    torusFrequencyNorm k ^ 2 = (galerkinFreqSq k : ℝ) := by
  unfold torusFrequencyNorm
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Complex.norm_intCast, sq_abs, galerkinFreqSq, Int.cast_sum, Int.cast_pow]

/-- The native pointwise coefficient equation gives the integrated
inverse-norm energy estimate on T³. -/
private theorem torus_inverseNorm_energy_of_measurable {ν start finish : ℝ} (htime : start ≤ finish)
    (hν : 0 ≤ ν) {c : ℝ → TorusSobolev 0} (hc : ContinuousOn c (Icc start finish))
    (hu : Measurable (fun p : ℝ × Frequency => torusVelocityCoeff (c p.1) p.2))
    (hf : Measurable (fun p : ℝ × Frequency => torusTransportForcing (c p.1) p.2))
    (hode : ∀ t ∈ Ioo start finish, ∀ k i,
      HasDerivAt (fun τ => (c τ).val k i) (fullFourierRhs ν (c t) k i) t) :
    (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c finish) k‖ / ENNReal.ofReal (torusFrequencyNorm k)
      ∂Measure.count) +
      ENNReal.ofReal (ν * (2 * Real.pi) ^ 2) * (∫⁻ t in Ioc start finish,
        ∫⁻ k, ENNReal.ofReal (torusFrequencyNorm k) * ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖
          ∂Measure.count) ≤
    (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c start) k‖ / ENNReal.ofReal (torusFrequencyNorm k)
      ∂Measure.count) +
      ENNReal.ofReal (18 * Real.pi) * (∫⁻ t in Ioc start finish,
        (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖ ∂Measure.count) ^ 2) := by
  refine inverseNorm_energy_of_fourier_ode Measure.count htime (mul_nonneg hν (sq_nonneg _))
    (ENNReal.ofReal (18 * Real.pi)) Measurable.of_discrete (fun _ => norm_nonneg _)
    _ _ hu hf ?_ ?_ ?_ ?_
  · intro k
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp_continuousOn
    exact continuousOn_pi.mpr fun i => (torusSobolevH0Coeff_continuous k i).comp_continuousOn hc
  · intro k
    apply ContinuousOn.neg
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp_continuousOn
    exact continuousOn_pi.mpr fun i => (continuous_torus_projectedTransport k i).comp_continuousOn hc
  · intro k t ht
    let toVec := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).symm.toContinuousLinearMap
    have hh : HasDerivAt (fun τ => (c τ).val k) (fun i => fullFourierRhs ν (c t) k i) t :=
      hasDerivAt_pi.mpr (hode t ht k)
    have hvec := toVec.hasFDerivAt.comp_hasDerivAt t hh
    change HasDerivAt (fun τ => torusVelocityCoeff (c τ) k)
      (WithLp.toLp 2 (fun i => fullFourierRhs ν (c t) k i) : EuclideanSpace ℂ (Fin 3)) t at hvec
    have heq : (WithLp.toLp 2 (fun i => fullFourierRhs ν (c t) k i) :
        EuclideanSpace ℂ (Fin 3)) = torusTransportForcing (c t) k -
          ((ν * (2 * Real.pi) ^ 2) * torusFrequencyNorm k ^ 2) • torusVelocityCoeff (c t) k := by
      rw [torusFrequencyNorm_sq]
      ext i
      simp only [torusTransportForcing, torusVelocityCoeff, fullFourierRhs,
        WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_smul, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
        Complex.real_smul]
      ring
      rfl
    rw [heq] at hvec
    exact hvec
  · intro t k
    have hbound := ENNReal.ofReal_le_ofReal (torus_projectedTransport_norm_le (c t) k)
    simp only [torusVelocityCoeff, torusTransportForcing, norm_neg]
    rw [lintegral_count]
    have hsum := ENNReal.ofReal_tsum_of_nonneg
      (fun p : Frequency => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (torus_amplitude_convolution_summable (c t) (c t) k)
    simp only [ENNReal.ofReal_mul (norm_nonneg _)] at hsum
    rw [← hsum]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact hbound.trans_eq (congrArg ENNReal.ofReal (by ring))

/-- A continuous native T³ path on the interval needs no global
measurability hypotheses. Extend it constantly at the endpoints and
use countability of the lattice for joint measurability. -/
theorem torus_inverseNorm_energy {ν start finish : ℝ} (htime : start ≤ finish)
    (hν : 0 ≤ ν) {c : ℝ → TorusSobolev 0} (hc : ContinuousOn c (Icc start finish))
    (hode : ∀ t ∈ Ioo start finish, ∀ k i,
      HasDerivAt (fun τ => (c τ).val k i) (fullFourierRhs ν (c t) k i) t) :
    (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c finish) k‖ / ENNReal.ofReal (torusFrequencyNorm k)
      ∂Measure.count) +
      ENNReal.ofReal (ν * (2 * Real.pi) ^ 2) * (∫⁻ t in Ioc start finish,
        ∫⁻ k, ENNReal.ofReal (torusFrequencyNorm k) * ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖
          ∂Measure.count) ≤
    (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c start) k‖ / ENNReal.ofReal (torusFrequencyNorm k)
      ∂Measure.count) +
      ENNReal.ofReal (18 * Real.pi) * (∫⁻ t in Ioc start finish,
        (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖ ∂Measure.count) ^ 2) := by
  let extended := IccExtend htime ((Icc start finish).domRestrict c)
  have hext : Continuous extended :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hc)
  have heq : EqOn extended c (Icc start finish) :=
    fun _ ht => IccExtend_of_mem htime _ ht
  have hv : Measurable (fun p : ℝ × Frequency => torusVelocityCoeff (extended p.1) p.2) := by
    apply measurable_from_prod_countable_left
    intro k
    apply ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp ?_).measurable
    exact continuous_pi fun i => (torusSobolevH0Coeff_continuous k i).comp hext
  have hf : Measurable (fun p : ℝ × Frequency => torusTransportForcing (extended p.1) p.2) := by
    apply measurable_from_prod_countable_left
    intro k
    apply ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp ?_).neg.measurable
    exact continuous_pi fun i => (continuous_torus_projectedTransport k i).comp hext
  have hode' (t : ℝ) (ht : t ∈ Ioo start finish) (k : Frequency) (i : Fin 3) :
      HasDerivAt (fun τ => (extended τ).val k i) (fullFourierRhs ν (extended t) k i) t := by
    rw [heq (Ioo_subset_Icc_self ht)]
    apply (hode t ht k i).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    rw [heq (Ioo_subset_Icc_self hτ)]
  have h := torus_inverseNorm_energy_of_measurable htime hν hext.continuousOn hv hf hode'
  have hD : (∫⁻ t in Ioc start finish,
        ∫⁻ k, ENNReal.ofReal (torusFrequencyNorm k) *
          ENNReal.ofReal ‖torusVelocityCoeff (extended t) k‖ ∂Measure.count) =
      (∫⁻ t in Ioc start finish,
        ∫⁻ k, ENNReal.ofReal (torusFrequencyNorm k) *
          ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖ ∂Measure.count) := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [heq (Ioc_subset_Icc_self ht)]
  have hB : (∫⁻ t in Ioc start finish,
        (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (extended t) k‖ ∂Measure.count) ^ 2) =
      (∫⁻ t in Ioc start finish,
        (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖ ∂Measure.count) ^ 2) := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [heq (Ioc_subset_Icc_self ht)]
  simpa only [heq ⟨htime, le_rfl⟩, heq ⟨le_rfl, htime⟩, hD, hB] using h

/-- Every component of the native Fourier right-hand side is
continuous on H⁰ at a fixed mode. -/
theorem continuous_torus_fullFourierRhs (ν : ℝ) (k : Frequency) (i : Fin 3) :
    Continuous (fun c : TorusSobolev 0 => fullFourierRhs ν c k i) := by
  change Continuous (fun c : TorusSobolev 0 =>
    -((ν * (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ) : ℝ) : ℂ) * c.val k i -
      coefficientLeray k (fullTransportCoefficients c k) i)
  exact (continuous_const.mul (torusSobolevH0Coeff_continuous k i)).sub
    (continuous_torus_projectedTransport k i)

/-- The native coefficient integral equation with a continuous state
implies the pointwise Fourier ODE at every interior time. -/
theorem torus_hasDerivAt_of_coefficient_integral {ν start finish : ℝ} (htime : start ≤ finish)
    {c : ℝ → TorusSobolev 0} (hc : ContinuousOn c (Icc start finish))
    (hpath : ∀ t ∈ Icc start finish, ∀ k i,
      (c t).val k i = (c start).val k i + ∫ s in start..t, fullFourierRhs ν (c s) k i) :
    ∀ t ∈ Ioo start finish, ∀ k i,
      HasDerivAt (fun τ => (c τ).val k i) (fullFourierRhs ν (c t) k i) t := by
  intro t ht k i
  let rhs (s : ℝ) := fullFourierRhs ν (c s) k i
  have hrhs : ContinuousOn rhs (Icc start finish) :=
    (continuous_torus_fullFourierRhs ν k i).comp_continuousOn hc
  let extended := IccExtend htime ((Icc start finish).domRestrict rhs)
  have hext : Continuous extended :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hrhs)
  have heq : EqOn extended rhs (Icc start finish) :=
    fun _ hs => IccExtend_of_mem htime _ hs
  have hprim := intervalIntegral.integral_hasDerivAt_right
    (hext.intervalIntegrable start t) hext.stronglyMeasurable.stronglyMeasurableAtFilter
    hext.continuousAt
  have hplus := hprim.const_add ((c start).val k i)
  rw [heq (Ioo_subset_Icc_self ht)] at hplus
  apply hplus.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [hpath s (Ioo_subset_Icc_self hs) k i]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.1.le]
  exact fun x hx => (heq ⟨hx.1, hx.2.trans hs.2.le⟩).symm

/-- The native strong coefficient contract supplies the pointwise
Fourier ODE at interior times. Its almost-everywhere right-hand side
upgrades through the continuous coefficient integral. -/
theorem torus_strongCoefficient_hasDerivAt {ν T : ℝ} {a : Field}
    {ha : SmoothSigmaZero a} (solution : GlobalStrongCoefficientNSE ν a ha) (hT : 0 < T) :
    let c (t : ℝ) := torusSobolevInclusion 0 (solution.state t)
    ∀ t ∈ Ioo (0 : ℝ) T, ∀ k i,
      HasDerivAt (fun τ => (c τ).val k i) (fullFourierRhs ν (c t) k i) t := by
  let c (t : ℝ) := torusSobolevInclusion 0 (solution.state t)
  have hc : ContinuousOn c (Icc 0 T) :=
    (torusSobolevInclusion 0).continuous.comp_continuousOn
      (solution.continuous.mono fun _ h => h.1)
  apply torus_hasDerivAt_of_coefficient_integral hT.le hc
  intro t ht k i
  let eval := torusSobolevH0Coeff k i
  have heval := congrArg eval (solution.time_integral t ht.1)
  change eval (c t) = eval (c 0 + ∫ s in (0 : ℝ)..t, solution.derivativeH0 s) at heval
  rw [map_add, ← eval.intervalIntegral_comp_comm (solution.derivative_integrable t ht.1)] at heval
  have hreplace : (∫ s in (0 : ℝ)..t, eval (solution.derivativeH0 s)) =
      ∫ s in (0 : ℝ)..t, fullFourierRhs ν (c s) k i := by
    simp only [intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := fun _ h => ⟨h.1.le, h.2.trans ht.2⟩
    filter_upwards [(solution.equation T hT).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))] with s hs
    exact (torusSobolevH0Coeff_apply k i (solution.derivativeH0 s)).trans (hs k i)
  rw [hreplace] at heval
  simpa only [eval, torusSobolevH0Coeff_apply] using heval

/-- The integrated inverse-norm inequality for a supplied native
T³ strong solution, with the initial radius measured on the prescribed datum. -/
theorem torus_strongCoefficient_inverseNorm_energy {ν T : ℝ} {a : Field}
    {ha : SmoothSigmaZero a} (solution : GlobalStrongCoefficientNSE ν a ha)
    (hν : 0 ≤ ν) (hT : 0 < T) :
    let c (t : ℝ) := torusSobolevInclusion 0 (solution.state t)
    let initial := torusSobolevInclusion 0 (smoothDatumSobolev 1 a ha.smooth ha.periodic)
    (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c T) k‖ / ENNReal.ofReal (torusFrequencyNorm k)
      ∂Measure.count) +
      ENNReal.ofReal (ν * (2 * Real.pi) ^ 2) * (∫⁻ t in Ioc (0 : ℝ) T,
        ∫⁻ k, ENNReal.ofReal (torusFrequencyNorm k) * ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖
          ∂Measure.count) ≤
    (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff initial k‖ / ENNReal.ofReal (torusFrequencyNorm k)
      ∂Measure.count) +
      ENNReal.ofReal (18 * Real.pi) * (∫⁻ t in Ioc (0 : ℝ) T,
        (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖ ∂Measure.count) ^ 2) := by
  let c (t : ℝ) := torusSobolevInclusion 0 (solution.state t)
  have hc : ContinuousOn c (Icc 0 T) :=
    (torusSobolevInclusion 0).continuous.comp_continuousOn
      (solution.continuous.mono fun _ h => h.1)
  have h := torus_inverseNorm_energy hT.le hν hc
    (torus_strongCoefficient_hasDerivAt solution hT)
  have hinit : c 0 = torusSobolevInclusion 0 (smoothDatumSobolev 1 a ha.smooth ha.periodic) :=
    congrArg (torusSobolevInclusion 0) solution.initial
  rw [hinit] at h
  exact h

end Measureman

#print axioms Measureman.torus_projectedTransport_coeff
#print axioms Measureman.continuous_torus_projectedTransport
#print axioms Measureman.torus_duhamel_of_fullFourierRhs
#print axioms Measureman.torus_coefficientLeray_eq_orthogonal
#print axioms Measureman.norm_torus_coefficientLeray_le
#print axioms Measureman.torus_amplitude_convolution_summable
#print axioms Measureman.torus_tensorCoefficient_le_amplitude
#print axioms Measureman.torus_projectedTransport_norm_le
#print axioms Measureman.torus_inverseNorm_energy
#print axioms Measureman.torus_hasDerivAt_of_coefficient_integral
#print axioms Measureman.torus_strongCoefficient_hasDerivAt
#print axioms Measureman.torus_strongCoefficient_inverseNorm_energy
