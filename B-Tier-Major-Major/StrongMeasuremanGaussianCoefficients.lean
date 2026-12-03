import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-! # Independent Gaussian coefficients for the real solenoidal Fourier series on T³

Each positive half-lattice frequency has two transverse polarizations and two real
phases. The Bool index is false for cosine and true for sine. The product law contains
independent standard normals. The square of the frequency-dependent scale gives the
fixed covariance on these coordinates.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace StrongMeasureman.TorusGaussian

abbrev Frequency := Fin 3 → ℤ

def Positive (k : Frequency) : Prop := ∃ i, 0 < k i ∧ ∀ j, j < i → k j = 0

abbrev HalfLattice := {k : Frequency // Positive k}
abbrev Index := HalfLattice × Fin 2 × Bool
abbrev Sample := Index → ℝ

theorem freq_ne_zero (j : HalfLattice) : j.1 ≠ 0 := by
  obtain ⟨i, hi, _⟩ := j.2
  intro h
  simp [h] at hi

/-- Two chosen frequencies cannot be an opposite pair. -/
theorem positive_add_ne_zero {k l : Frequency} (hk : Positive k) (hl : Positive l) :
    k + l ≠ 0 := by
  rintro h
  obtain ⟨i, hi, hki⟩ := hk
  obtain ⟨j, hj, hlj⟩ := hl
  have hz (t : Fin 3) : k t + l t = 0 := congrFun h t
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := hz i
    rw [hlj i hij, add_zero] at this
    omega
  · have := hz i
    omega
  · have := hz j
    rw [hki j hji, zero_add] at this
    omega

def normSq (k : Frequency) : ℝ := ∑ i, (k i : ℝ) ^ 2

noncomputable def sigma (k : Frequency) : ℝ := Real.exp (-normSq k)

theorem sigma_pos (k : Frequency) : 0 < sigma k := Real.exp_pos _

theorem sigma_sq (k : Frequency) : (sigma k) ^ 2 = Real.exp (-2 * normSq k) := by
  rw [sigma, sq, ← Real.exp_add]
  congr 1
  ring

/-- The probability space is fixed before a viscosity, cutoff, or time is selected. -/
noncomputable def standardLaw : Measure Sample := Measure.infinitePi (fun _ : Index ↦ gaussianReal 0 1)

instance : IsProbabilityMeasure standardLaw := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

noncomputable def coefficient (j : Index) (ω : Sample) : ℝ := sigma j.1.1 * ω j

@[fun_prop] theorem measurable_coefficient (j : Index) : Measurable (coefficient j) :=
  measurable_const.mul (measurable_pi_apply j)

theorem independent_coefficients : iIndepFun coefficient standardLaw :=
  iIndepFun_infinitePi (fun _ ↦ measurable_const.mul measurable_id')

theorem map_coefficient (j : Index) :
    standardLaw.map (coefficient j) = gaussianReal 0 (Real.exp (-2 * normSq j.1.1)).toNNReal := by
  have heval : standardLaw.map (fun ω : Sample ↦ ω j) = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval _ _
  have hscale : Measurable (fun x : ℝ ↦ sigma j.1.1 * x) := measurable_const.mul measurable_id
  rw [show coefficient j = (sigma j.1.1 * ·) ∘ (fun ω : Sample ↦ ω j) from rfl,
    ← Measure.map_map hscale (measurable_pi_apply j), heval,
    gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp [sigma_sq, (Real.exp_pos _).le]

theorem mean_coefficient (j : Index) : ∫ ω, coefficient j ω ∂standardLaw = 0 := by
  calc
    _ = ∫ x : ℝ, x ∂standardLaw.map (coefficient j) :=
      (integral_map (measurable_coefficient j).aemeasurable measurable_id.aestronglyMeasurable).symm
    _ = 0 := by rw [map_coefficient, integral_id_gaussianReal]

theorem variance_coefficient (j : Index) :
    Var[coefficient j; standardLaw] = Real.exp (-2 * normSq j.1.1) := by
  have h := variance_map (X := fun x : ℝ ↦ x) (μ := standardLaw)
    measurable_id.aemeasurable (measurable_coefficient j).aemeasurable
  simpa [map_coefficient, (Real.exp_pos _).le, Function.comp_def] using h.symm

theorem second_moment_coefficient (j : Index) :
    ∫ ω, (coefficient j ω) ^ 2 ∂standardLaw = Real.exp (-2 * normSq j.1.1) := by
  simpa [variance_eq_integral (measurable_coefficient j).aemeasurable, mean_coefficient]
    using variance_coefficient j

theorem integrable_sq_coefficient (j : Index) :
    Integrable (fun ω ↦ (coefficient j ω)^2) standardLaw := by
  have hg : MemLp id 2 (standardLaw.map (coefficient j)) := by
    rw [map_coefficient]
    exact memLp_id_gaussianReal _
  have h := (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_coefficient j).aemeasurable).mp hg
  exact h.integrable_sq

/-- Expected energy of a finite group of modes for any deterministic weights. -/
theorem integral_finite_weighted_energy (s : Finset Index) (w : Index → ℝ) :
    ∫ ω, ∑ j ∈ s, w j * (coefficient j ω) ^ 2 ∂standardLaw =
      ∑ j ∈ s, w j * Real.exp (-2 * normSq j.1.1) := by
  rw [integral_finsetSum s (fun j _ ↦ (integrable_sq_coefficient j).const_mul (w j))]
  simp only [integral_const_mul, second_moment_coefficient]

/-- Tonelli converts summable weighted variances into almost-sure finiteness of the
corresponding weighted Fourier energy under the single fixed coefficient law. -/
theorem ae_summable_weighted_energy (w : Index → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : Summable (fun j ↦ w j * Real.exp (-2 * normSq j.1.1))) :
    ∀ᵐ ω ∂standardLaw, Summable (fun j ↦ w j * (coefficient j ω)^2) := by
  let Z (j : Index) (ω : Sample) := ENNReal.ofReal (w j * (coefficient j ω)^2)
  have hmeas (j : Index) : Measurable (Z j) :=
    (measurable_const.mul ((measurable_coefficient j).pow_const 2)).ennreal_ofReal
  have hZ (j : Index) : ∫⁻ ω, Z j ω ∂standardLaw =
      ENNReal.ofReal (w j * Real.exp (-2 * normSq j.1.1)) := by
    have hnonneg (ω : Sample) : 0 ≤ w j * (coefficient j ω)^2 := mul_nonneg (hw j) (sq_nonneg _)
    change ∫⁻ ω, ENNReal.ofReal (w j * (coefficient j ω)^2) ∂standardLaw = _
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_sq_coefficient j).const_mul (w j))
      (Filter.Eventually.of_forall hnonneg), integral_const_mul, second_moment_coefficient]
  have hfinite : ∫⁻ ω, ∑' j, Z j ω ∂standardLaw ≠ ∞ := by
    rw [lintegral_tsum (fun j ↦ (hmeas j).aemeasurable)]
    simpa only [hZ] using hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hmeas) hfinite] with ω hω
  simpa only [Z, ENNReal.toReal_ofReal (mul_nonneg (hw _) (sq_nonneg _))] using
    ENNReal.summable_toReal hω.ne

end StrongMeasureman.TorusGaussian
