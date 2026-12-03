import StrongMeasuremanFixedLaw

/-! # Finite Gaussian prefix tests for gradient-energy certificates

The omitted initial Fourier coordinates are independent of every event on
the selected prefix. Their weighted trace gives an explicit penalty when
enlarging a finite-dimensional certificate to the full random datum.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace StrongMeasureman.TorusGaussian

noncomputable section

/-- Gradient energy of a unit real Fourier mode. -/
def gradientWeight (j : Index) : ℝ := 4 * Real.pi ^ 2 * normSq j.1.1

theorem gradientWeight_nonneg (j : Index) : 0 ≤ gradientWeight j := by
  have hk : 0 ≤ normSq j.1.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold gradientWeight
  positivity

/-- Squared gradient norm of the omitted sampled Fourier coefficients. -/
def omittedGradientEnergy (J : Finset Index) (ω : Sample) : ℝ≥0∞ :=
  ∑' j : {i : Index // i ∉ J}, ENNReal.ofReal (gradientWeight j * (coefficient j ω)^2)

/-- The trace of the fixed gradient covariance outside this prefix. -/
def omittedGradientTrace (J : Finset Index) : ℝ≥0∞ :=
  ∑' j : {i : Index // i ∉ J}, ENNReal.ofReal (gradientWeight j * Real.exp (-2 * normSq j.val.1.1))

theorem omittedGradientTrace_ne_top (J : Finset Index) : omittedGradientTrace J ≠ ∞ := by
  have h : Summable (fun j : Index => gradientWeight j * Real.exp (-2 * normSq j.1.1)) := by
    refine (summable_sobolev_variance 1).of_nonneg_of_le (fun j =>
      mul_nonneg (gradientWeight_nonneg j) (Real.exp_pos _).le) ?_
    intro j
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (by unfold gradientWeight; linarith) (Real.exp_pos _).le
  exact (h.subtype fun j => j ∉ J).tsum_ofReal_ne_top

private abbrev coordinates (S : Set Index) : MeasurableSpace Sample :=
  ⨆ j ∈ S, MeasurableSpace.comap (fun ω : Sample => ω j) inferInstance

private theorem measurable_observed {S : Set Index} {j : Index} (hj : j ∈ S) :
    Measurable[coordinates S] (fun ω : Sample => ω j) := by
  exact measurable_iff_comap_le.mpr (le_iSup₂_of_le j hj le_rfl)

private theorem measurable_omittedFrom (J : Finset Index) :
    Measurable[coordinates (↑J : Set Index)ᶜ] (omittedGradientEnergy J) := by
  let : MeasurableSpace Sample := coordinates (↑J : Set Index)ᶜ
  apply Measurable.tsum
  intro j
  have hm := measurable_observed (S := (↑J : Set Index)ᶜ) j.property
  exact (measurable_const.mul ((measurable_const.mul hm).pow_const 2)).ennreal_ofReal

@[fun_prop] theorem measurable_omittedGradientEnergy (J : Finset Index) :
    Measurable (omittedGradientEnergy J) := by
  exact (measurable_omittedFrom J).mono (iSup₂_le fun j _ =>
    (measurable_pi_apply j).comap_le) le_rfl

/-- Tonelli and the exact fixed-law coefficient variances compute the
expectation of the full omitted energy, with no truncation of the tail. -/
theorem lintegral_omittedGradientEnergy (J : Finset Index) :
    ∫⁻ ω, omittedGradientEnergy J ω ∂standardLaw = omittedGradientTrace J := by
  unfold omittedGradientEnergy omittedGradientTrace
  rw [lintegral_tsum]
  · congr 1
    funext j
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_sq_coefficient j).const_mul (gradientWeight j))
      (.of_forall fun ω => mul_nonneg (gradientWeight_nonneg j) (sq_nonneg _)),
      integral_const_mul, second_moment_coefficient]
  · intro j
    exact (measurable_const.mul ((measurable_coefficient j).pow_const 2)).ennreal_ofReal.aemeasurable

/-- Above the threshold, the omitted energy contributes at least the threshold
times the mass of that event to its exact covariance integral. -/
theorem omittedGradient_tail_bound (J : Finset Index) (δ : ℝ≥0∞)
    (hδ : δ ≠ 0) (hδ' : δ ≠ ∞) :
    standardLaw {ω | δ ≤ omittedGradientEnergy J ω} ≤ omittedGradientTrace J / δ := by
  let S := {ω | δ ≤ omittedGradientEnergy J ω}
  have hm : MeasurableSet S := measurableSet_le measurable_const (measurable_omittedGradientEnergy J)
  apply (ENNReal.le_div_iff_mul_le (.inl hδ) (.inl hδ')).mpr
  calc
    standardLaw S * δ = ∫⁻ _ in S, δ ∂standardLaw := by
      rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
    _ ≤ ∫⁻ ω in S, omittedGradientEnergy J ω ∂standardLaw :=
      lintegral_mono_ae ((ae_restrict_iff' hm).mpr (.of_forall fun _ h => h))
    _ ≤ ∫⁻ ω, omittedGradientEnergy J ω ∂standardLaw := setLIntegral_le_lintegral _ _
    _ = omittedGradientTrace J := lintegral_omittedGradientEnergy J

/-- The probability of a finite standard-coordinate prefix event and an
omitted-energy event factors into the finite Gaussian integral and tail mass. -/
theorem prefix_omittedGradient_factor (J : Finset Index) (U : Set (J → ℝ)) (hU : MeasurableSet U)
    (V : Set ℝ≥0∞) (hV : MeasurableSet V) :
    standardLaw (J.restrict ⁻¹' U ∩ omittedGradientEnergy J ⁻¹' V) =
      (Measure.pi (fun _ : J => gaussianReal 0 1)) U * standardLaw (omittedGradientEnergy J ⁻¹' V) := by
  have hind : iIndepFun (fun (j : Index) (ω : Sample) => ω j) standardLaw :=
    iIndepFun_infinitePi (X := fun (_ : Index) (r : ℝ) => r) (fun _ => measurable_id)
  have hsplit : Indep (coordinates (↑J : Set Index)) (coordinates (↑J : Set Index)ᶜ) standardLaw :=
    indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le) hind.iIndep disjoint_compl_right
  have hm : Measurable[coordinates (↑J : Set Index)] (J.restrict : Sample → (J → ℝ)) := by
    let : MeasurableSpace Sample := coordinates (↑J : Set Index)
    exact measurable_pi_lambda _ fun j => measurable_observed (S := (↑J : Set Index)) j.property
  rw [(hsplit.indepSet_of_measurableSet (hm hU) ((measurable_omittedFrom J) hV)).measure_inter_eq_mul]
  congr 1
  rw [← Measure.map_apply (Finset.measurable_restrict J) hU]
  exact congrArg (fun μ : Measure (J → ℝ) => μ U) (Measure.infinitePi_map_restrict _)

/-- The deterministic margin is the squared certificate radius minus the
gradient distance from a sampled finite prefix to the given center. -/
def prefixCertificateMargin (J : Finset Index) (center : J → ℝ) (radius : ℝ) (x : J → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (radius^2 -
    ∑ j : J, gradientWeight j * (sigma j.val.1.1 * x j - center j)^2)

@[fun_prop] theorem measurable_prefixCertificateMargin (J : Finset Index) (center : J → ℝ) (radius : ℝ) :
    Measurable (prefixCertificateMargin J center radius) := by
  unfold prefixCertificateMargin
  fun_prop

/-- Finite union of prefix ellipsoids with at least the specified strict margin. -/
def prefixCertificatePass {k : ℕ} (J : Finset Index) (center : Fin k → J → ℝ) (radius : Fin k → ℝ)
    (δ : ℝ≥0∞) : Set (J → ℝ) := {x | ∃ i, δ < prefixCertificateMargin J (center i) (radius i) x}

theorem measurableSet_prefixCertificatePass {k : ℕ} (J : Finset Index) (center : Fin k → J → ℝ)
    (radius : Fin k → ℝ) (δ : ℝ≥0∞) : MeasurableSet (prefixCertificatePass J center radius δ) := by
  simp only [prefixCertificatePass, Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun i : Fin k =>
    measurableSet_lt (measurable_const (a := δ)) (measurable_prefixCertificateMargin J (center i) (radius i)))

/-- Samples for which a listed center covers both the prefix error and the
omitted gradient energy in its full certificate radius. -/
def certifiedCoefficientSamples {k : ℕ} (J : Finset Index) (center : Fin k → J → ℝ)
    (radius : Fin k → ℝ) : Set Sample := {ω | ∃ i, omittedGradientEnergy J ω <
      prefixCertificateMargin J (center i) (radius i) (J.restrict ω)}

theorem measurableSet_certifiedCoefficientSamples {k : ℕ} (J : Finset Index)
    (center : Fin k → J → ℝ) (radius : Fin k → ℝ) :
    MeasurableSet (certifiedCoefficientSamples J center radius) := by
  simp only [certifiedCoefficientSamples, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i : Fin k => measurableSet_lt (measurable_omittedGradientEnergy J)
    ((measurable_prefixCertificateMargin J (center i) (radius i)).comp (Finset.measurable_restrict J))

/-- For every finite Gaussian prefix test the probability of passing and
having a sufficiently small independent tail is bounded from below. The
truncated subtraction stays valid when the trace exceeds the threshold. -/
theorem prefix_small_omittedGradient_probability (J : Finset Index) (U : Set (J → ℝ))
    (hU : MeasurableSet U) (δ : ℝ≥0∞) (hδ : δ ≠ 0) (hδ' : δ ≠ ∞) :
    (Measure.pi (fun _ : J => gaussianReal 0 1)) U * (1 - omittedGradientTrace J / δ) ≤
      standardLaw (J.restrict ⁻¹' U ∩ omittedGradientEnergy J ⁻¹' Set.Iio δ) := by
  rw [prefix_omittedGradient_factor J U hU _ measurableSet_Iio]
  gcongr
  have hu := omittedGradient_tail_bound J δ hδ hδ'
  have he : omittedGradientEnergy J ⁻¹' Set.Iio δ =
      {ω | δ ≤ omittedGradientEnergy J ω}ᶜ := by
    ext ω
    simp
  rw [he, prob_compl_eq_one_sub (measurableSet_le measurable_const (measurable_omittedGradientEnergy J))]
  exact tsub_le_tsub_left hu _

/-- An explicit finite Gaussian integral times a computable trace penalty
bounds the full union of coefficient-space certificate balls from below. -/
theorem certificate_probability_lower_bound {k : ℕ} (J : Finset Index)
    (center : Fin k → J → ℝ) (radius : Fin k → ℝ) (δ : ℝ≥0∞) (hδ : δ ≠ 0) (hδ' : δ ≠ ∞) :
    (Measure.pi (fun _ : J => gaussianReal 0 1)) (prefixCertificatePass J center radius δ) *
      (1 - omittedGradientTrace J / δ) ≤ standardLaw (certifiedCoefficientSamples J center radius) := by
  refine (prefix_small_omittedGradient_probability J _ (measurableSet_prefixCertificatePass J _ _ δ)
    δ hδ hδ').trans (measure_mono ?_)
  intro ω hω
  obtain ⟨i, hi⟩ := hω.1
  exact ⟨i, lt_trans hω.2 hi⟩

/-- A deterministic residual certificate may certify every ball for a
common all-cutoff native budget. Its soundness is the sole analytic
premise of the resulting probability bound. -/
theorem nativeBudget_probability_of_certificates {k : ℕ} (J : Finset Index)
    (center : Fin k → J → ℝ) (radius : Fin k → ℝ) (δ : ℝ≥0∞) (hδ : δ ≠ 0) (hδ' : δ ≠ ∞)
    (ν : ℝ) (hν : 0 < ν) (M : ℕ)
    (hsound : ∀ᵐ ω ∂standardLaw, ω ∈ certifiedCoefficientSamples J center radius →
      (⨆ n, torusBudgetAction ν hν n (datum ω)) ≤ (M : ℝ≥0∞)) :
    (Measure.pi (fun _ : J => gaussianReal 0 1)) (prefixCertificatePass J center radius δ) *
      (1 - omittedGradientTrace J / δ) ≤
      standardLaw {ω | (⨆ n, torusBudgetAction ν hν n (datum ω)) ≤ (M : ℝ≥0∞)} :=
  (certificate_probability_lower_bound J center radius δ hδ hδ').trans (measure_mono_ae hsound)

#print axioms omittedGradientTrace_ne_top
#print axioms lintegral_omittedGradientEnergy
#print axioms prefix_omittedGradient_factor
#print axioms prefix_small_omittedGradient_probability
#print axioms certificate_probability_lower_bound
#print axioms nativeBudget_probability_of_certificates

end
end StrongMeasureman.TorusGaussian
