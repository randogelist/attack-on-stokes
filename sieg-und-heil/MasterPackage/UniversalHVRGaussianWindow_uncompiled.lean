import MasterPackage.UniversalHVRRealBoundaryLift_uncompiled
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace MasterPackage.UniversalHVRGaussianWindow

open LanglandsAssembly
open MasterPackage.UniversalHVRRealBoundaryLift

/-!
# Concrete Gaussian window realization

This module constructs the previous GaussianWindowCertificate using
the Gaussian integral and Fourier transform, finite-band Fubini, and
two exponent-splitting tail estimates. All constants are chosen before
the arithmetic cutoff. The window construction does not consume any
arithmetic cancellation, RH premise, or historical project axiom.

Source-only candidate; native verification is outstanding.
-/

def bell (a v u : ℝ) : ℝ := Real.exp (-a * (u - v) ^ 2)

theorem bell_nonneg (a v u : ℝ) : 0 ≤ bell a v u :=
  (Real.exp_pos _).le

theorem bell_integrable (a v : ℝ) (ha : 0 < a) :
    Integrable (bell a v) := by
  exact (integrable_exp_neg_mul_sq ha).comp_sub_right v

theorem bell_integral (a v : ℝ) :
    (∫ u : ℝ, bell a v u) = Real.sqrt (Real.pi / a) := by
  unfold bell
  rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-a * x ^ 2)) v]
  exact integral_gaussian a

/-- Gaussian tail on any measurable set separated from the center. -/
theorem bell_tail (a v d : ℝ) (ha : 0 < a) (hd : 0 ≤ d)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hfar : ∀ u ∈ S, d ≤ |u - v|) :
    (∫ u in S, bell a v u) ≤
      Real.exp (-(a / 2) * d ^ 2) * Real.sqrt (Real.pi / (a / 2)) := by
  let c := Real.exp (-(a / 2) * d ^ 2)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have ha2 : 0 < a / 2 := by linarith
  have hwide := (bell_integrable (a / 2) v ha2).const_mul c
  calc
    _ ≤ ∫ u in S, c * bell (a / 2) v u := by
      apply setIntegral_mono_on (bell_integrable a v ha).integrableOn
        hwide.integrableOn hS
      intro u hu
      have hs : d ^ 2 ≤ (u - v) ^ 2 := by
        simpa only [sq_abs] using
          pow_le_pow_left₀ hd (hfar u hu) 2
      have h := mul_le_mul_of_nonneg_left hs ha2.le
      unfold bell
      dsimp [c]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    _ ≤ ∫ u : ℝ, c * bell (a / 2) v u :=
      integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall (fun u => mul_nonneg hc (bell_nonneg _ _ _))) hwide
    _ = _ := by rw [integral_const_mul, bell_integral]; rfl

def density (V v u : ℝ) : ℝ :=
  bell (1 / (2 * V)) v u / Real.sqrt (2 * Real.pi * V)

theorem density_nonneg (V v u : ℝ) (hV : 0 < V) :
    0 ≤ density V v u := by
  unfold density
  positivity

theorem density_integrable (V v : ℝ) (hV : 0 < V) :
    Integrable (density V v) := by
  have ha : 0 < 1 / (2 * V) := by positivity
  simpa only [density, div_eq_mul_inv] using
    (bell_integrable (1 / (2 * V)) v ha).mul_const
      (Real.sqrt (2 * Real.pi * V))⁻¹

theorem density_integral_one (V v : ℝ) (hV : 0 < V) :
    (∫ u : ℝ, density V v u) = 1 := by
  have hp := Real.pi_pos
  have hden : 2 * V ≠ 0 := mul_ne_zero (by norm_num) hV.ne'
  have hsq : 0 < 2 * Real.pi * V := by positivity
  have he : Real.pi / (1 / (2 * V)) = 2 * Real.pi * V := by
    field_simp [hden] <;> ring
  unfold density
  rw [integral_div, bell_integral, he, div_self (Real.sqrt_pos.2 hsq).ne']

theorem density_set_range (V v : ℝ) (hV : 0 < V) (S : Set ℝ) :
    0 ≤ (∫ u in S, density V v u) ∧ (∫ u in S, density V v u) ≤ 1 := by
  refine ⟨integral_nonneg (fun u => density_nonneg V v u hV), ?_⟩
  rw [← density_integral_one V v hV]
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall (fun u => density_nonneg V v u hV))
    (density_integrable V v hV)

/-- The normalized Gaussian tail is bounded by twice the half-exponent
factor. The factor two is a harmless upper bound for sqrt(2). -/
theorem density_tail (V v d : ℝ) (hV : 0 < V) (hd : 0 ≤ d)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hfar : ∀ u ∈ S, d ≤ |u - v|) :
    (∫ u in S, density V v u) ≤ 2 * Real.exp (-(d ^ 2 / (4 * V))) := by
  have hp := Real.pi_pos
  have hsq : 0 < 2 * Real.pi * V := by positivity
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * V) := Real.sqrt_pos.2 hsq
  have ha : 0 < 1 / (2 * V) := by positivity
  have hh := bell_tail (1 / (2 * V)) v d ha hd S hS hfar
  have he : -(1 / (2 * V) / 2) * d ^ 2 = -(d ^ 2 / (4 * V)) := by
    field_simp [hV.ne'] <;> ring
  have hf : Real.pi / (1 / (2 * V) / 2) = 4 * Real.pi * V := by
    field_simp [hV.ne'] <;> ring
  rw [he, hf] at hh
  have hroot : Real.sqrt (4 * Real.pi * V) ≤
      2 * Real.sqrt (2 * Real.pi * V) := by
    calc
      _ ≤ Real.sqrt (4 * (2 * Real.pi * V)) := by
        apply Real.sqrt_le_sqrt
        nlinarith only [mul_nonneg hp.le hV.le]
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  unfold density
  rw [integral_div, div_eq_mul_inv]
  calc
    _ ≤ Real.exp (-(d ^ 2 / (4 * V))) * Real.sqrt (4 * Real.pi * V) *
          (Real.sqrt (2 * Real.pi * V))⁻¹ :=
      mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hsqrt.le)
    _ ≤ Real.exp (-(d ^ 2 / (4 * V))) * (2 * Real.sqrt (2 * Real.pi * V)) *
          (Real.sqrt (2 * Real.pi * V))⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hroot (Real.exp_pos _).le)
        (inv_nonneg.mpr hsqrt.le)
    _ = _ := by field_simp [hsqrt.ne'] <;> ring

def timeBell (V t : ℝ) : ℝ := bell (V / 2) 0 t / (2 * Real.pi)

theorem timeBell_integrable (V : ℝ) (hV : 0 < V) :
    Integrable (timeBell V) := by
  simpa only [timeBell, div_eq_mul_inv] using
    (bell_integrable (V / 2) 0 (by linarith)).mul_const (2 * Real.pi)⁻¹

/-- The real normalizing constants agree exactly. -/
theorem fourier_normalization (V : ℝ) (hV : 0 < V) :
    Real.sqrt (Real.pi / (V / 2)) / (2 * Real.pi) =
      (Real.sqrt (2 * Real.pi * V))⁻¹ := by
  have hp := Real.pi_pos
  have ha : 0 < Real.pi / (V / 2) := by positivity
  have hb : 0 < 2 * Real.pi * V := by positivity
  have hroot : Real.sqrt (2 * Real.pi * V) ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  apply (sq_eq_sq₀ (by positivity) (by positivity)).1
  rw [div_pow, Real.sq_sqrt ha.le, inv_pow, Real.sq_sqrt hb.le]
  field_simp [hp.ne', hV.ne'] <;> ring

/-- Literal Gaussian Fourier atom, with no external transform premise. -/
theorem timeBell_fourier_atom (V x : ℝ) (hV : 0 < V) :
    (∫ t : ℝ, (timeBell V t : ℂ) *
      Complex.exp (Complex.I * ((x * t : ℝ) : ℂ))) =
      (density V 0 x : ℂ) := by
  have hp := Real.pi_pos
  have hb : 0 < (((V / 2 : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_re]; linarith
  have ht := fourierIntegral_gaussian hb (x : ℂ)
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hcast : ((Real.pi : ℂ) / ((V / 2 : ℝ) : ℂ)) ^
      (1 / 2 : ℂ) = (Real.sqrt (Real.pi / (V / 2)) : ℂ) := by
    rw [hhalf, ← Complex.ofReal_div, ← Complex.ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow]
  have he : (-(x : ℂ) ^ 2 / (4 * ((V / 2 : ℝ) : ℂ))) =
      ((-(1 / (2 * V)) * x ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp [show (V : ℂ) ≠ 0 by exact_mod_cast hV.ne'] <;> ring
  rw [hcast, he, ← Complex.ofReal_exp] at ht
  have hread :
      (fun t : ℝ => (timeBell V t : ℂ) *
        Complex.exp (Complex.I * ((x * t : ℝ) : ℂ))) =
      fun t => (1 / (2 * Real.pi : ℂ)) *
        (Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
          Complex.exp (-((V / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) := by
    funext t
    unfold timeBell bell
    simp only [sub_zero, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_exp]
    simp only [mul_assoc]
    ring
  have hnormReal : (1 / (2 * Real.pi)) *
      Real.sqrt (Real.pi / (V / 2)) =
        (Real.sqrt (2 * Real.pi * V))⁻¹ := by
    calc
      _ = Real.sqrt (Real.pi / (V / 2)) / (2 * Real.pi) := by ring
      _ = _ := fourier_normalization V hV
  have hnormComplex : (1 / (2 * Real.pi : ℂ)) *
      (Real.sqrt (Real.pi / (V / 2)) : ℂ) =
        (Real.sqrt (2 * Real.pi * V) : ℂ)⁻¹ := by
    exact_mod_cast hnormReal
  rw [hread, integral_const_mul, ht, ← mul_assoc, hnormComplex]
  unfold density bell
  simp only [sub_zero, Complex.ofReal_div, Complex.ofReal_exp]
  rw [div_eq_mul_inv]
  ring

def band (a b : ℝ) : Set ℝ := Icc a b

def bandTone (a b t : ℝ) : ℂ :=
  ∫ u in band a b, Complex.exp (Complex.I * ((u * t : ℝ) : ℂ))

theorem bandTone_norm (a b t : ℝ) (hab : a ≤ b) :
    ‖bandTone a b t‖ ≤ b - a := by
  unfold bandTone
  calc
    _ ≤ ∫ u in band a b, ‖Complex.exp (Complex.I * ((u * t : ℝ) : ℂ))‖ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      simp only [Complex.norm_exp_I_mul_ofReal]
      unfold band
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hab]

/-- Fubini on the finite band. The product integrand has norm equal to
the integrable time Gaussian, independent of the band coordinate. -/
theorem gaussian_band_fubini (V a b v : ℝ) (hV : 0 < V) (hab : a ≤ b) :
    (∫ t : ℝ, (timeBell V t : ℂ) * bandTone a b t * tone v t) =
      ((∫ u in band a b, density V v u : ℝ) : ℂ) := by
  let μ : Measure ℝ := volume.restrict (band a b)
  let f : ℝ → ℝ → ℂ := fun t u =>
    (timeBell V t : ℂ) * Complex.exp (Complex.I * (((u - v) * t : ℝ) : ℂ))
  have hfcont : Continuous (Function.uncurry f) := by
    unfold f timeBell bell Function.uncurry
    fun_prop
  have hfnorm (t u : ℝ) : ‖f t u‖ = timeBell V t := by
    unfold f
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by unfold timeBell bell; positivity),
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hfi : Integrable (Function.uncurry f) (volume.prod μ) := by
    apply (integrable_prod_iff hfcont.aestronglyMeasurable).2
    constructor
    · exact Eventually.of_forall (fun t => by
        have hcont : Continuous (f t) := by unfold f; fun_prop
        exact hcont.continuousOn.integrableOn_Icc)
    · have heq : (fun t : ℝ => ∫ u, ‖f t u‖ ∂μ) =
          fun t => (b - a) * timeBell V t := by
        funext t
        simp_rw [hfnorm]
        change (∫ u in band a b, timeBell V t) = _
        unfold band
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]
      rw [heq]
      exact (timeBell_integrable V hV).const_mul _
  have ht (t : ℝ) : (timeBell V t : ℂ) * bandTone a b t * tone v t =
      ∫ u, f t u ∂μ := by
    unfold bandTone tone
    change (timeBell V t : ℂ) *
      (∫ u, Complex.exp (Complex.I * ((u * t : ℝ) : ℂ)) ∂μ) *
      Complex.exp (Complex.I * ((-v * t : ℝ) : ℂ)) = _
    rw [← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with u
    unfold f
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hu (u : ℝ) : (∫ t : ℝ, f t u) = (density V v u : ℂ) := by
    unfold f
    rw [timeBell_fourier_atom V (u - v) hV]
    simp only [density, bell, sub_zero]
  simp_rw [ht]
  rw [integral_integral_swap hfi]
  simp_rw [hu]
  exact integral_complex_ofReal

theorem variance_pos (B η L : ℝ) (hB : 0 < B) (hη : 0 < η) (hL : 0 < L) :
    0 < variance B η L := by unfold variance; positivity

theorem gaussianKernel_norm_bound
    (B η L t : ℝ) (hB : 0 < B) (hη : 0 < η) (hL : 0 < L) :
    ‖gaussianKernel B η L t‖ ≤
      (L / (2 * Real.pi)) * bell (variance B η L / 2) 0 t := by
  have hab : η * L ≤ (1 + η) * L := by nlinarith
  have h := bandTone_norm (η * L) ((1 + η) * L) t hab
  have hlen : (1 + η) * L - η * L = L := by ring
  rw [hlen] at h
  change ‖((Real.exp (-variance B η L * t ^ 2 / 2) /
      (2 * Real.pi) : ℝ) : ℂ) * bandTone (η * L) ((1 + η) * L) t‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (Real.exp (-variance B η L * t ^ 2 / 2) / (2 * Real.pi)) * L :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      unfold bell
      simp only [sub_zero]
      rw [show -variance B η L * t ^ 2 / 2 = -(variance B η L / 2) * t ^ 2 by ring]
      ring

theorem gaussianKernel_integrable
    (B η L : ℝ) (hB : 0 < B) (hη : 0 < η) (hL : 0 < L) :
    Integrable (gaussianKernel B η L) := by
  have hV := variance_pos B η L hB hη hL
  let μ : Measure ℝ := volume.restrict (band (η * L) ((1 + η) * L))
  have hcont : Continuous (Function.uncurry
      (fun t u : ℝ => Complex.exp (Complex.I * ((u * t : ℝ) : ℂ)))) := by
    unfold Function.uncurry
    fun_prop
  have hband : AEStronglyMeasurable
      (bandTone (η * L) ((1 + η) * L)) volume := by
    exact (hcont.stronglyMeasurable.integral_prod_right (ν := μ)).aestronglyMeasurable
  apply ((bell_integrable (variance B η L / 2) 0 (by linarith)).const_mul
    (L / (2 * Real.pi))).mono'
  · change AEStronglyMeasurable (fun t : ℝ =>
      ((Real.exp (-variance B η L * t ^ 2 / 2) / (2 * Real.pi) : ℝ) : ℂ) *
        bandTone (η * L) ((1 + η) * L) t) volume
    exact (show Continuous (fun t : ℝ =>
      ((Real.exp (-variance B η L * t ^ 2 / 2) / (2 * Real.pi) : ℝ) : ℂ)) by
        fun_prop).aestronglyMeasurable.mul hband
  · exact Eventually.of_forall (fun t => gaussianKernel_norm_bound B η L t hB hη hL)

theorem gaussianKernel_response
    (B η L v : ℝ) (hB : 0 < B) (hη : 0 < η) (hL : 0 < L) :
    (∫ t : ℝ, gaussianKernel B η L t * tone v t) =
      (gaussianResponse B η L v : ℂ) := by
  have hV := variance_pos B η L hB hη hL
  have hab : η * L ≤ (1 + η) * L := by nlinarith
  have hh := gaussian_band_fubini (variance B η L) (η * L) ((1 + η) * L) v hV hab
  have hk (t : ℝ) : gaussianKernel B η L t =
      (timeBell (variance B η L) t : ℂ) * bandTone (η * L) ((1 + η) * L) t := by
    unfold gaussianKernel timeBell bell bandTone band
    simp only [sub_zero]
    rw [show -variance B η L * t ^ 2 / 2 = -(variance B η L / 2) * t ^ 2 by ring]
  have hr (u : ℝ) : density (variance B η L) v u =
      Real.exp (-(u - v) ^ 2 / (2 * variance B η L)) /
        Real.sqrt (2 * Real.pi * variance B η L) := by
    unfold density bell
    congr 2
    ring
  simp_rw [hk]
  rw [hh]
  unfold gaussianResponse band
  simp_rw [hr]

theorem gaussianResponse_range
    (B η L v : ℝ) (hB : 0 < B) (hη : 0 < η) (hL : 0 < L) :
    0 ≤ gaussianResponse B η L v ∧ gaussianResponse B η L v ≤ 1 := by
  have h := density_set_range (variance B η L) v (variance_pos B η L hB hη hL)
    (Icc (η * L) ((1 + η) * L))
  unfold density bell at h
  unfold gaussianResponse
  simpa only [show ∀ u : ℝ, -(1 / (2 * variance B η L)) * (u - v) ^ 2 =
    -(u - v) ^ 2 / (2 * variance B η L) by intro u; ring] using h

/-- All-frequency separation at distance eta*L from the band edges. -/
theorem gaussianResponse_high
    (B η L v : ℝ) (hB : 0 < B) (hη : 0 < η) (hL : 0 < L)
    (hv : 2 * η * L < v) (hvL : v ≤ L) :
    1 - gaussianResponse B η L v ≤ 2 * Real.exp (-(B + 2) * L) ∧
      gaussianResponse B η L (-v) ≤ 2 * Real.exp (-(B + 2) * L) := by
  let V := variance B η L
  let S := Icc (η * L) ((1 + η) * L)
  have hV : 0 < V := variance_pos B η L hB hη hL
  have hd : 0 ≤ η * L := by positivity
  have hS : MeasurableSet S := measurableSet_Icc
  have hf (u : ℝ) : density V v u =
      Real.exp (-(u - v) ^ 2 / (2 * V)) / Real.sqrt (2 * Real.pi * V) := by
    unfold density bell; congr 2; ring
  have hread (w : ℝ) : gaussianResponse B η L w = ∫ u in S, density V w u := by
    unfold gaussianResponse density bell
    apply integral_congr_ae
    filter_upwards with u
    congr 2
    ring
  have he : -((η * L) ^ 2 / (4 * V)) = -(B + 2) * L := by
    dsimp [V, variance]
    field_simp [hη.ne', hL.ne', show B + 2 ≠ 0 by linarith] <;> ring
  constructor
  · rw [hread v, ← density_integral_one V v hV, ← setIntegral_compl hS (density_integrable V v hV)]
    have ht := density_tail V v (η * L) hV hd Sᶜ hS.compl (by
      intro u hu
      change ¬ (η * L ≤ u ∧ u ≤ (1 + η) * L) at hu
      by_cases hlu : u < η * L
      · have hh : η * L ≤ -(u - v) := by linarith
        exact hh.trans (neg_le_abs _)
      · have hgu : (1 + η) * L < u :=
          lt_of_not_ge (fun h => hu ⟨le_of_not_gt hlu, h⟩)
        exact (show η * L ≤ u - v by linarith).trans (le_abs_self _))
    simpa only [he] using ht
  · rw [hread (-v)]
    have ht := density_tail V (-v) (η * L) hV hd S hS (by
      intro u hu
      have hlow : η * L ≤ u := hu.1
      exact (show η * L ≤ u - -v by linarith).trans (le_abs_self _))
    simpa only [he] using ht

theorem gaussianKernel_tail
    (B η L T : ℝ) (hB : 0 < B) (hη : 0 < η) (hL : 0 < L) (hT : 0 < T) :
    (∫ t in (Icc (-T) T)ᶜ, ‖gaussianKernel B η L t‖) ≤
      (L / (2 * Real.pi)) * Real.exp (-(variance B η L / 4) * T ^ 2) *
        Real.sqrt (Real.pi / (variance B η L / 4)) := by
  let V := variance B η L
  let S : Set ℝ := (Icc (-T) T)ᶜ
  have hV : 0 < V := variance_pos B η L hB hη hL
  have hc : 0 ≤ L / (2 * Real.pi) := by positivity
  have hS : MeasurableSet S := measurableSet_Icc.compl
  have hfar : ∀ t ∈ S, T ≤ |t - 0| := by
    intro t ht
    change ¬ (-T ≤ t ∧ t ≤ T) at ht
    rw [sub_zero]
    by_contra hn
    have hh := abs_lt.mp (lt_of_not_ge hn)
    exact ht ⟨hh.1.le, hh.2.le⟩
  have hh := bell_tail (V / 2) 0 T (by linarith) hT.le S hS hfar
  have hmono : (∫ t in S, ‖gaussianKernel B η L t‖) ≤
      ∫ t in S, (L / (2 * Real.pi)) * bell (V / 2) 0 t := by
    apply setIntegral_mono_on
      (gaussianKernel_integrable B η L hB hη hL).norm.integrableOn
      ((bell_integrable (V / 2) 0 (by linarith)).const_mul _).integrableOn hS
    intro t _
    exact gaussianKernel_norm_bound B η L t hB hη hL
  change (∫ t in S, ‖gaussianKernel B η L t‖) ≤ _
  calc
    _ ≤ ∫ t in S, (L / (2 * Real.pi)) * bell (V / 2) 0 t := hmono
    _ = (L / (2 * Real.pi)) * (∫ t in S, bell (V / 2) 0 t) := by rw [integral_const_mul]
    _ ≤ (L / (2 * Real.pi)) *
        (Real.exp (-(V / 2 / 2) * T ^ 2) * Real.sqrt (Real.pi / (V / 2 / 2))) :=
      mul_le_mul_of_nonneg_left hh hc
    _ = _ := by rw [show V / 2 / 2 = V / 4 by ring]; ring

/-- All quantitative constants are selected before the cutoff.
This is the actual GaussianWindowSupply of the previous module. -/
theorem GAUSSIAN_WINDOW_SUPPLY_NATIVE : GaussianWindowSupply := by
  intro B ε hB hε
  let η : ℝ := min (1 / 4) (ε / (4 * B))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηs : η < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hηb : 2 * B * η ≤ ε := by
    have h := (le_div_iff₀ (show 0 < 4 * B by positivity)).mp
      (show η ≤ ε / (4 * B) from min_le_right _ _)
    nlinarith only [h, hε]
  let T : ℝ := 4 * (B + 2) / η
  have hT : 0 < T := by dsimp [T]; positivity
  let λ : ℝ := η ^ 2 / (4 * (B + 2))
  have hλ : 0 < λ := by dsimp [λ]; positivity
  let C₁ : ℝ := (2 / ε) / (2 * Real.pi)
  let C₂ : ℝ := Real.sqrt (Real.pi / (λ * Real.log 2 / 4)) / (2 * Real.pi)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  let C : ℝ := 2 + C₁ + C₂
  have hC : 0 ≤ C := by dsimp [C]; linarith
  have hC2 : 2 ≤ C := by dsimp [C]; linarith
  have hCC₁ : C₁ ≤ C := by dsimp [C]; linarith
  have hCC₂ : C₂ ≤ C := by dsimp [C]; linarith
  have hscale2 (m : ℕ) : (2 : ℝ) ≤ scale m := by
    unfold scale
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog (m : ℕ) : 0 < Real.log (scale m) :=
    Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le (hscale2 m))
  refine ⟨{
    eta := η
    eta_pos := hη
    eta_small := hηs
    eta_budget := hηb
    T := T
    T_pos := hT
    C := C
    C_nonneg := hC
    integrable := fun m => gaussianKernel_integrable B η _ hB hη (hlog m)
    response := fun m v => gaussianKernel_response B η _ v hB hη (hlog m)
    range := fun m v => gaussianResponse_range B η _ v hB hη (hlog m)
    high := ?_
    peak := ?_
    tail := ?_ }⟩
  · intro m v hv hvL
    have hh := gaussianResponse_high B η (Real.log (scale m)) v hB hη (hlog m) hv hvL
    have he : Real.exp (-(B + 2) * Real.log (scale m)) = scale m ^ (-B - 2) := by
      rw [Real.rpow_def_of_pos (scale_pos m)]
      congr 1
      ring
    rw [he] at hh
    have hpow : scale m ^ (-B - 2) ≤ scale m ^ (-B - 1) :=
      Real.rpow_le_rpow_of_exponent_le (scale_one_le m) (by linarith)
    have hle : 2 * scale m ^ (-B - 2) ≤ C * scale m ^ (-B - 1) :=
      (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg (scale_pos m).le _))
    exact ⟨hh.1.trans hle, hh.2.trans hle⟩
  · intro m t ht
    let x := scale m
    let L := Real.log x
    have hx : 0 < x := scale_pos m
    have hL : 0 < L := hlog m
    have hV := variance_pos B η L hB hη hL
    have hbell : bell (variance B η L / 2) 0 t ≤ 1 := by
      unfold bell
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hhalf : 0 < ε / 2 := by linarith
    have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (ε / 2))
    rw [Real.log_rpow hx] at hl
    -- Use a positive multiplication rather than a logarithmic asymptotic.
    have hLp' : L ≤ x ^ (ε / 2) / (ε / 2) := by
      apply (le_div_iff₀ hhalf).2
      dsimp [L]
      nlinarith only [hl]
    have hnorm := gaussianKernel_norm_bound B η L t hB hη hL
    calc
      _ ≤ (L / (2 * Real.pi)) * bell (variance B η L / 2) 0 t := hnorm
      _ ≤ L / (2 * Real.pi) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hbell (by positivity)
      _ ≤ (x ^ (ε / 2) / (ε / 2)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hLp' (by positivity)
      _ = C₁ * x ^ (ε / 2) := by
        dsimp [C₁]
        field_simp [hε.ne', Real.pi_ne_zero] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCC₁ (Real.rpow_nonneg hx.le _)
  · intro m
    let x := scale m
    let L := Real.log x
    have hx : 0 < x := scale_pos m
    have hL : 0 < L := hlog m
    have hV := variance_pos B η L hB hη hL
    have hminL : Real.log 2 ≤ L :=
      Real.log_le_log (by norm_num) (hscale2 m)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hv : variance B η L = λ * L := by
      unfold variance λ
      ring
    have hdecay : -(variance B η L / 4) * T ^ 2 = -(B + 2) * L := by
      dsimp [variance, T]
      field_simp [hη.ne', show B + 2 ≠ 0 by linarith] <;> ring
    have hexp : Real.exp (-(B + 2) * L) = x ^ (-B - 2) := by
      rw [Real.rpow_def_of_pos hx]
      dsimp [L]
      congr 1
      ring
    have hden : 0 < λ * Real.log 2 / 4 := by positivity
    have hdenle : λ * Real.log 2 / 4 ≤ variance B η L / 4 := by
      rw [hv]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hminL hλ.le) (by norm_num)
    have hroot : Real.sqrt (Real.pi / (variance B η L / 4)) ≤
        Real.sqrt (Real.pi / (λ * Real.log 2 / 4)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le hden hdenle)
    have hLx : L ≤ x := by dsimp [L]; linarith [Real.log_le_sub_one_of_pos hx]
    have htail := gaussianKernel_tail B η L T hB hη hL hT
    rw [hdecay, hexp] at htail
    calc
      _ ≤ (L / (2 * Real.pi)) * x ^ (-B - 2) *
          Real.sqrt (Real.pi / (variance B η L / 4)) := htail
      _ ≤ (x / (2 * Real.pi)) * x ^ (-B - 2) *
          Real.sqrt (Real.pi / (λ * Real.log 2 / 4)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hLx (by positivity))
            (Real.rpow_nonneg hx.le _)
        · exact hroot
        · positivity
        · positivity
      _ = C₂ * x ^ (-B - 1) := by
        have hpow : x * x ^ (-B - 2) = x ^ (-B - 1) := by
          calc
            _ = x ^ (1 : ℝ) * x ^ (-B - 2) := by rw [Real.rpow_one]
            _ = _ := by
              rw [← Real.rpow_add hx]
              congr 1
              ring
        dsimp [C₂]
        calc
          _ = (Real.sqrt (Real.pi / (λ * Real.log 2 / 4)) / (2 * Real.pi)) *
              (x * x ^ (-B - 2)) := by ring
          _ = _ := by rw [hpow]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCC₂ (Real.rpow_nonneg hx.le _)

/-- The Gaussian supply is now internal to the real boundary lift. -/
theorem SINGLE_HEIGHT_SUBPOLY_OF_REAL_L1_NATIVE
    (a : ℕ → ℂ) (ξ : ℕ → ℝ)
    (hfreq : ∀ m, ∀ j ∈ Finset.range m, ξ j ≤ Real.log (scale m))
    (hMass : PolynomialFrequencyMass a ξ)
    (hL1 : RealBoundaryL1Subpoly a ξ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ m : ℕ, ‖signal a ξ m 0‖ ≤ C * scale m ^ ε :=
  SINGLE_HEIGHT_SUBPOLY_OF_REAL_L1 a ξ hfreq hMass hL1 GAUSSIAN_WINDOW_SUPPLY_NATIVE

end MasterPackage.UniversalHVRGaussianWindow

#print axioms MasterPackage.UniversalHVRGaussianWindow.timeBell_fourier_atom
#print axioms MasterPackage.UniversalHVRGaussianWindow.gaussian_band_fubini
#print axioms MasterPackage.UniversalHVRGaussianWindow.GAUSSIAN_WINDOW_SUPPLY_NATIVE
#print axioms MasterPackage.UniversalHVRGaussianWindow.SINGLE_HEIGHT_SUBPOLY_OF_REAL_L1_NATIVE
