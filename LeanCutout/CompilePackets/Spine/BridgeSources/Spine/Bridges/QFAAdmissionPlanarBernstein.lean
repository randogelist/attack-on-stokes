import Spine.Bridges.QFAAdmissionPlanarResidual
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # O1/M2: quantitative Bernstein bounds in the physical Fourier normalization

The Fourier variable has wave number rho=2*pi*|xi|. A test whose spectrum
is supported in rho<=R has coordinate derivative bounded in L-infinity
by sqrt(pi)/(2*pi) * R^2 times its L2 norm, and each second coordinate
derivative has L2 norm bounded by R^2 times its L2 norm.

These are spatial estimates on actual Schwartz Fourier tests, with no
PDE or higher regularity assumption on the weak velocity. They supply
the two quantitative estimates for the remaining planar momentum port.
The density of suitable real transverse spectra and its identification
with the lowSq dual norm, and time-dependent testing, remain separate.
Native compilation of this candidate and its imports is pending.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.QFAAdmissionPlanarBernstein

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal Topology SchwartzMap FourierTransform LineDeriv InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional QFAAdmissionO1 QFAAdmissionGradient
open QFAAdmissionPlanar QFAAdmissionPlanarStream

noncomputable section

abbrev SpectrumTest := 𝓢(Plane, CVec 2)

/-- The radius is the physical wave number rather than cycle frequency. -/
def BandSupported (R : ℝ) (f : SpectrumTest) : Prop :=
  ∀ ξ : Plane, R < radius ξ → f ξ = 0

def disk (R : ℝ) : Set Plane := Metric.closedBall 0 (R/(2*Real.pi))

theorem mem_disk_iff {R : ℝ} {ξ : Plane} :
    ξ ∈ disk R ↔ radius ξ ≤ R := by
  unfold disk radius
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ (by positivity : 0 < 2*Real.pi)]
  rw [mul_comm ‖ξ‖]

theorem lowSet_square {R : ℝ} (hR : 0 ≤ R) :
    lowSet 2 (R^2) = disk R := by
  ext ξ
  rw [mem_disk_iff]
  change radius ξ ^ 2 ≤ R^2 ↔ radius ξ ≤ R
  exact sq_le_sq₀ (radius_nonneg ξ) hR

/-- Exact area of the physical-frequency disk. -/
theorem disk_volume (R : ℝ) :
    volume (disk R) =
      ENNReal.ofReal (R/(2*Real.pi)) ^ 2 * ENNReal.ofReal Real.pi := by
  exact EuclideanSpace.volume_closedBall_fin_two _ _

private theorem disk_volume_finite (R : ℝ) : volume (disk R) ≠ ⊤ := by
  rw [disk_volume]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- Cauchy--Schwarz on the actual disk and its exact two-dimensional area. -/
theorem band_L1_le (f : SpectrumTest) {R : ℝ} (hR : 0 ≤ R)
    (hf : BandSupported R f) :
    ‖f.toLp 1 (volume : Measure Plane)‖ ≤
      (Real.sqrt Real.pi * (R/(2*Real.pi))) *
        ‖f.toLp 2 (volume : Measure Plane)‖ := by
  let B := disk R
  let μ : Measure Plane := volume.restrict B
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (disk_volume_finite R)
  have hc : MemLp (fun _ : Plane => (1:ℝ)) 2 μ := memLp_const _
  have hn : MemLp (fun ξ : Plane => ‖f ξ‖) 2 μ :=
    ((f.memLp 2 volume).norm.restrict B)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ)
    Real.HolderConjugate.two_two
    (f:=fun ξ : Plane => ‖f ξ‖) (g:=fun _ : Plane => (1:ℝ))
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => zero_le_one)
    (by simpa using hn) (by simpa using hc)
  simp only [mul_one, Real.rpow_two, Real.one_rpow] at h
  simp_rw [← Real.sqrt_eq_rpow] at h
  have eq1 : (∫ ξ : Plane, ‖f ξ‖ ∂μ) = ∫ ξ : Plane, ‖f ξ‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro ξ hξ
    rw [hf ξ (lt_of_not_ge (fun h => hξ (mem_disk_iff.mpr h))), norm_zero]
  have eq2 : (∫ ξ : Plane, ‖f ξ‖^2 ∂μ) = ∫ ξ : Plane, ‖f ξ‖^2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro ξ hξ
    rw [hf ξ (lt_of_not_ge (fun h => hξ (mem_disk_iff.mpr h)))]
    simp
  have area : (∫ _ : Plane, (1:ℝ) ∂μ) =
      Real.pi * (R/(2*Real.pi))^2 := by
    rw [integral_const, smul_eq_mul, mul_one]
    change (μ Set.univ).toReal = _
    rw [show μ Set.univ = volume B from Measure.restrict_apply_univ B]
    dsimp [B]
    rw [disk_volume, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal Real.pi_nonneg]
    ring
  have norm2 : ‖f.toLp 2 (volume : Measure Plane)‖ =
      Real.sqrt (∫ ξ : Plane, ‖f ξ‖^2) := by
    rw [SchwartzMap.norm_toLp' (by norm_num) (by simp), Real.sqrt_eq_rpow]
    norm_num
  have areaRoot : Real.sqrt (Real.pi * (R/(2*Real.pi))^2) =
      Real.sqrt Real.pi * (R/(2*Real.pi)) := by
    rw [Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq (by positivity)]
  rw [eq1, eq2, area, ← norm2, areaRoot] at h
  rw [SchwartzMap.norm_toLp_one, mul_comm]
  exact h

/-- Fourier multiplier of one literal coordinate derivative. -/
def derivSymbol (i : Fin 2) (f : SpectrumTest) : SpectrumTest :=
  (2*Real.pi*Complex.I) •
    SchwartzMap.smulLeftCLM (CVec 2) (fun ξ : Plane => inner ℝ ξ (e i)) f

theorem derivSymbol_eval (i : Fin 2) (f : SpectrumTest) (ξ : Plane) :
    derivSymbol i f ξ =
      (2*Real.pi*Complex.I : ℂ) • ((inner ℝ ξ (e i)) • f ξ) := by
  unfold derivSymbol
  rw [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]

theorem derivSymbol_support {R : ℝ} {f : SpectrumTest}
    (h : BandSupported R f) (i : Fin 2) : BandSupported R (derivSymbol i f) := by
  intro ξ hξ
  rw [derivSymbol_eval, h ξ hξ, smul_zero, smul_zero]

theorem derivSymbol_pointwise (f : SpectrumTest) (i : Fin 2) (ξ : Plane) :
    ‖derivSymbol i f ξ‖ ≤ radius ξ * ‖f ξ‖ := by
  have hc : ‖(2*Real.pi*Complex.I : ℂ)‖ = 2*Real.pi := by
    simp [norm_mul, Complex.norm_real, abs_of_nonneg Real.pi_nonneg]
  have he : ‖e i‖ = 1 := by simp [e]
  have hi : ‖inner ℝ ξ (e i)‖ ≤ ‖ξ‖ := by
    simpa only [he, mul_one] using (norm_inner_le_norm ξ (e i))
  rw [derivSymbol_eval, norm_smul, norm_smul, hc]
  unfold radius
  calc
    _ ≤ (2*Real.pi)*(‖ξ‖*‖f ξ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) (by positivity)
    _ = _ := by ring

/-- The L2 multiplier bound, including the zero spectrum outside the disk. -/
theorem derivSymbol_L2 (f : SpectrumTest) {R : ℝ} (hR : 0 ≤ R)
    (hf : BandSupported R f) (i : Fin 2) :
    ‖(derivSymbol i f).toLp 2 (volume : Measure Plane)‖ ≤
      R * ‖f.toLp 2 (volume : Measure Plane)‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(derivSymbol i f).coeFn_toLp 2 volume,
    f.coeFn_toLp 2 volume] with ξ hξ hfξ
  rw [hξ, hfξ]
  by_cases hb : radius ξ ≤ R
  · exact (derivSymbol_pointwise f i ξ).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  · rw [derivSymbol_eval, hf ξ (lt_of_not_ge hb)]
    simp

private theorem inverse_L2 (f : SpectrumTest) :
    ‖(𝓕⁻ f).toLp 2 (volume : Measure Plane)‖ =
      ‖f.toLp 2 (volume : Measure Plane)‖ := by
  simpa only [fourier_fourierInv_eq] using
    (SchwartzMap.norm_fourier_toL2_eq (𝓕⁻ f : SpectrumTest)).symm

private theorem inverse_pointwise (f : SpectrumTest) (x : Plane) :
    ‖(𝓕⁻ f : SpectrumTest) x‖ ≤ ‖f.toLp 1 (volume : Measure Plane)‖ := by
  rw [SchwartzMap.fourierInv_apply_eq]
  change ‖(𝓕 f : SpectrumTest) (-x)‖ ≤ _
  exact SchwartzMap.norm_fourier_apply_le_toLp_one f (-x)

theorem inverse_coordinate_derivative (f : SpectrumTest) (i : Fin 2) :
    ∂_{e i} (𝓕⁻ f : SpectrumTest) = 𝓕⁻ (derivSymbol i f) :=
  SchwartzMap.lineDerivOp_fourierInv_eq f (e i)

/-- The planar Bernstein estimate in wave-number units. It is linear in
the squared cutoff k=R^2 and contains no inverse power of the radius. -/
theorem bernstein_first (f : SpectrumTest) {R : ℝ} (hR : 0 ≤ R)
    (hf : BandSupported R f) (i : Fin 2) (x : Plane) :
    ‖(∂_{e i} (𝓕⁻ f : SpectrumTest)) x‖ ≤
      (Real.sqrt Real.pi/(2*Real.pi)) * R^2 *
        ‖f.toLp 2 (volume : Measure Plane)‖ := by
  rw [inverse_coordinate_derivative]
  calc
    _ ≤ ‖(derivSymbol i f).toLp 1 (volume : Measure Plane)‖ :=
      inverse_pointwise _ x
    _ ≤ (Real.sqrt Real.pi*(R/(2*Real.pi))) *
        ‖(derivSymbol i f).toLp 2 (volume : Measure Plane)‖ :=
      band_L1_le _ hR (derivSymbol_support hf i)
    _ ≤ (Real.sqrt Real.pi*(R/(2*Real.pi))) *
        (R*‖f.toLp 2 (volume : Measure Plane)‖) :=
      mul_le_mul_of_nonneg_left (derivSymbol_L2 f hR hf i) (by positivity)
    _ = _ := by ring

/-- The viscosity term can be integrated by parts onto the band test:
the L2 size of each second derivative is at most k times the test norm. -/
theorem bernstein_second (f : SpectrumTest) {R : ℝ} (hR : 0 ≤ R)
    (hf : BandSupported R f) (i j : Fin 2) :
    ‖(∂_{e j} (∂_{e i} (𝓕⁻ f : SpectrumTest))).toLp 2 (volume : Measure Plane)‖ ≤
      R^2 * ‖f.toLp 2 (volume : Measure Plane)‖ := by
  rw [inverse_coordinate_derivative, inverse_coordinate_derivative, inverse_L2]
  calc
    _ ≤ R * ‖(derivSymbol i f).toLp 2 (volume : Measure Plane)‖ :=
      derivSymbol_L2 _ hR (derivSymbol_support hf i) j
    _ ≤ R*(R*‖f.toLp 2 (volume : Measure Plane)‖) :=
      mul_le_mul_of_nonneg_left (derivSymbol_L2 f hR hf i) hR
    _ = _ := by ring

#check @lowSet_square
#check @band_L1_le
#check @bernstein_first
#check @bernstein_second

end
end AttackOnStokes.Bridges.QFAAdmissionPlanarBernstein
