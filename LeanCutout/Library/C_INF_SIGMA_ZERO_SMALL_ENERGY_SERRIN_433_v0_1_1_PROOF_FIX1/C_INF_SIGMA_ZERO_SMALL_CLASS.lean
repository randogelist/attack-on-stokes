import Mathlib

/-!
# C_INF_SIGMA_ZERO_SMALL_CLASS

STATUS = A_TIER_CANDIDATE.
TARGET = native Windows Lean 4.33.0 with the matching cached Mathlib.
LOCAL_LEAN_EXECUTIONS = 0.

Concrete normalized unit-torus fields, C-infinity smoothness, physical
Fourier coefficients, and the homogeneous H^(1/2) admission class.
The extended nonnegative Fourier sum prevents divergent real series from
being admitted through Lean's totalized real `tsum` or `toReal`.

This module instantiates the datum class. It contains no NSE-existence,
continuation, or uniqueness assertion and no analytic endpoint parameter.
-/

set_option autoImplicit false
set_option Elab.async true

open MeasureTheory Set
open scoped Topology ENNReal BigOperators ContDiff

noncomputable section
namespace CInfSigmaZeroSmall

abbrev Torus := UnitAddTorus (Fin 3)
abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Field := Torus → Vec
abbrev ScalarField := Torus → ℝ
abbrev Frequency := Fin 3 → ℤ

/-- Product of the probability Haar measures on the three unit circles. -/
def torusMeasure : Measure Torus :=
  Measure.pi (fun _ : Fin 3 =>
    (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))))

def quotientPoint (x : Vec) : Torus := fun i => (x i : AddCircle (1 : ℝ))

def liftField (f : Field) (x : Vec) : Vec := f (quotientPoint x)

def coordinateShift (x : Torus) (j : Fin 3) (s : ℝ) : Torus :=
  Function.update x j (x j + (s : AddCircle (1 : ℝ)))

def coordinatePartial (f : ScalarField) (j : Fin 3) (x : Torus) : ℝ :=
  deriv (fun s : ℝ => f (coordinateShift x j s)) 0

def divergence (f : Field) (x : Torus) : ℝ :=
  ∑ i : Fin 3, coordinatePartial (fun y => f y i) i x

/-- `∞` is C-infinity. In this Mathlib version `⊤` would mean analytic. -/
def SmoothField (f : Field) : Prop := ContDiff ℝ ∞ (liftField f)

def MeanZero (f : Field) : Prop := (∫ x, f x ∂torusMeasure) = 0

def Solenoidal (f : Field) : Prop := ∀ x, divergence f x = 0

def SmoothDatum (f : Field) : Prop :=
  SmoothField f ∧ MeanZero f ∧ Solenoidal f

/-- Actual normalized Fourier coefficients, component by component. -/
def fourierCoeff (f : Field) (k : Frequency) (i : Fin 3) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x : Torus => (f x i : ℂ)) k

/-- Physical frequency of the unit torus: `2*pi*|k|`. -/
def frequency (k : Frequency) : ℝ :=
  2 * Real.pi * Real.sqrt (∑ i : Fin 3, (k i : ℝ) ^ 2)

/-- Squared homogeneous H^(1/2) Fourier density, with Euclidean vector mass. -/
def criticalDensity (f : Field) (k : Frequency) : ℝ :=
  frequency k * ∑ i : Fin 3, ‖fourierCoeff f k i‖ ^ 2

/-- An infinite physical Fourier energy remains infinity. -/
def criticalMass (f : Field) : ℝ≥0∞ :=
  ∑' k : Frequency, ENNReal.ofReal (criticalDensity f k)

def criticalSize (f : Field) : ℝ≥0∞ :=
  criticalMass f ^ (1 / 2 : ℝ)

/-- Use with `FiniteCriticalNorm`, which every admitted datum satisfies. -/
def criticalNorm (f : Field) : ℝ := (criticalSize f).toReal

def FiniteCriticalNorm (f : Field) : Prop := criticalSize f ≠ ⊤

/-- Exact finite homogeneous H^(1/2) open ball inside C-infinity_{sigma,0}. -/
def K (ν C3 : ℝ) : Set Field :=
  {f | SmoothDatum f ∧
    criticalSize f < ENNReal.ofReal (ν / (8 * C3 ^ 3))}

/-- A concrete datum together with its admission proof. -/
abbrev Datum (ν C3 : ℝ) := {f : Field // f ∈ K ν C3}

theorem frequency_nonneg (k : Frequency) : 0 ≤ frequency k := by
  unfold frequency
  positivity

theorem criticalDensity_nonneg (f : Field) (k : Frequency) :
    0 ≤ criticalDensity f k := by
  apply mul_nonneg (frequency_nonneg k)
  exact Finset.sum_nonneg (fun i _ => sq_nonneg ‖fourierCoeff f k i‖)

theorem criticalNorm_nonneg (f : Field) : 0 ≤ criticalNorm f :=
  ENNReal.toReal_nonneg

theorem criticalMass_toReal (f : Field) :
    (criticalMass f).toReal = ∑' k : Frequency, criticalDensity f k := by
  unfold criticalMass
  calc
    (∑' k : Frequency, ENNReal.ofReal (criticalDensity f k)).toReal =
        ∑' k : Frequency, (ENNReal.ofReal (criticalDensity f k)).toReal :=
      ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)
    _ = ∑' k : Frequency, criticalDensity f k :=
      tsum_congr (fun k => ENNReal.toReal_ofReal (criticalDensity_nonneg f k))

theorem criticalNorm_eq_sqrt_tsum (f : Field) :
    criticalNorm f = Real.sqrt (∑' k : Frequency, criticalDensity f k) := by
  rw [criticalNorm, criticalSize, ← ENNReal.toReal_rpow,
    criticalMass_toReal, Real.sqrt_eq_rpow]

theorem criticalMass_ne_top_of_finite {f : Field} (hf : FiniteCriticalNorm f) :
    criticalMass f ≠ ⊤ := by
  intro htop
  apply hf
  change criticalMass f ^ (1 / 2 : ℝ) = ⊤
  rw [htop]
  exact ENNReal.top_rpow_of_pos (by norm_num)

theorem summable_criticalDensity_of_finite {f : Field}
    (hf : FiniteCriticalNorm f) : Summable (criticalDensity f) := by
  have hm : (∑' k : Frequency, ENNReal.ofReal (criticalDensity f k)) ≠ ⊤ :=
    criticalMass_ne_top_of_finite hf
  have hs := ENNReal.summable_toReal hm
  have heq : (fun k : Frequency =>
      (ENNReal.ofReal (criticalDensity f k)).toReal) = criticalDensity f :=
    funext (fun k => ENNReal.toReal_ofReal (criticalDensity_nonneg f k))
  rw [heq] at hs
  exact hs

theorem finite_of_summable_criticalDensity {f : Field}
    (hf : Summable (criticalDensity f)) : FiniteCriticalNorm f := by
  change (∑' k : Frequency, ENNReal.ofReal (criticalDensity f k)) ^
    (1 / 2 : ℝ) ≠ ⊤
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf.tsum_ofReal_ne_top

theorem finiteCriticalNorm_iff_summable (f : Field) :
    FiniteCriticalNorm f ↔ Summable (criticalDensity f) :=
  ⟨summable_criticalDensity_of_finite, finite_of_summable_criticalDensity⟩

/-- The extended admission predicate is exactly the finite real norm inequality. -/
theorem mem_K_iff {ν C3 : ℝ} (hC3 : 0 < C3) (f : Field) :
    f ∈ K ν C3 ↔
      SmoothDatum f ∧ FiniteCriticalNorm f ∧
        8 * C3 ^ 3 * criticalNorm f < ν := by
  have hden : 0 < 8 * C3 ^ 3 := by positivity
  constructor
  · rintro ⟨hsm, hsmall⟩
    have hf : FiniteCriticalNorm f := hsmall.ne_top
    have hr : criticalNorm f < ν / (8 * C3 ^ 3) :=
      (ENNReal.lt_ofReal_iff_toReal_lt hf).mp hsmall
    refine ⟨hsm, hf, ?_⟩
    simpa only [mul_comm] using (lt_div_iff₀ hden).mp hr
  · rintro ⟨hsm, hf, hsmall⟩
    refine ⟨hsm, (ENNReal.lt_ofReal_iff_toReal_lt hf).mpr ?_⟩
    change criticalNorm f < ν / (8 * C3 ^ 3)
    apply (lt_div_iff₀ hden).mpr
    simpa only [mul_comm] using hsmall

/-- Primary exact class signature: the series, its convergence, and its strict radius. -/
theorem C_INF_SIGMA_ZERO_SMALL_CLASS_EXACT
    (ν C3 : ℝ) (hC3 : 0 < C3) (f : Field) :
    f ∈ K ν C3 ↔
      SmoothDatum f ∧ Summable (criticalDensity f) ∧
        8 * C3 ^ 3 * Real.sqrt (∑' k : Frequency, criticalDensity f k) < ν := by
  rw [mem_K_iff hC3 f, finiteCriticalNorm_iff_summable,
    criticalNorm_eq_sqrt_tsum]

theorem smooth_of_mem_K {ν C3 : ℝ} {f : Field} (hf : f ∈ K ν C3) :
    SmoothDatum f := hf.1

theorem finite_of_mem_K {ν C3 : ℝ} {f : Field} (hf : f ∈ K ν C3) :
    FiniteCriticalNorm f := hf.2.ne_top

theorem summable_of_mem_K {ν C3 : ℝ} {f : Field} (hf : f ∈ K ν C3) :
    Summable (criticalDensity f) :=
  summable_criticalDensity_of_finite (finite_of_mem_K hf)

theorem criticalNorm_lt_of_mem_K {ν C3 : ℝ} {f : Field}
    (hf : f ∈ K ν C3) : criticalNorm f < ν / (8 * C3 ^ 3) :=
  (ENNReal.lt_ofReal_iff_toReal_lt (finite_of_mem_K hf)).mp hf.2

theorem smallness_of_mem_K {ν C3 : ℝ} (hC3 : 0 < C3)
    {f : Field} (hf : f ∈ K ν C3) : 8 * C3 ^ 3 * criticalNorm f < ν :=
  ((mem_K_iff hC3 f).mp hf).2.2

theorem viscosity_pos_of_mem_K {ν C3 : ℝ} (hC3 : 0 < C3)
    {f : Field} (hf : f ∈ K ν C3) : 0 < ν := by
  have hsmall := smallness_of_mem_K hC3 hf
  have hn := criticalNorm_nonneg f
  have hc : 0 ≤ 8 * C3 ^ 3 := by positivity
  exact lt_of_le_of_lt (mul_nonneg hc hn) hsmall

theorem coercivity_of_mem_K {ν C3 : ℝ} (hC3 : 0 < C3)
    {f : Field} (hf : f ∈ K ν C3) :
    7 * ν / 8 < ν - C3 ^ 3 * criticalNorm f := by
  have hsmall := smallness_of_mem_K hC3 hf
  nlinarith

theorem K_mono_viscosity {ν μ C3 : ℝ} (hC3 : 0 < C3) (hνμ : ν ≤ μ) :
    K ν C3 ⊆ K μ C3 := by
  intro f hf
  rcases (mem_K_iff hC3 f).mp hf with ⟨hsm, hfin, hsmall⟩
  exact (mem_K_iff hC3 f).mpr ⟨hsm, hfin, lt_of_lt_of_le hsmall hνμ⟩

@[simp] theorem fourierCoeff_zero (k : Frequency) (i : Fin 3) :
    fourierCoeff (0 : Field) k i = 0 := by
  simp [fourierCoeff, UnitAddTorus.mFourierCoeff]

@[simp] theorem criticalDensity_zero (k : Frequency) :
    criticalDensity (0 : Field) k = 0 := by
  simp [criticalDensity]

@[simp] theorem criticalMass_zero : criticalMass (0 : Field) = 0 := by
  simp [criticalMass]

@[simp] theorem criticalSize_zero : criticalSize (0 : Field) = 0 := by
  rw [criticalSize, criticalMass_zero]
  exact ENNReal.zero_rpow_of_pos (by norm_num)

@[simp] theorem criticalNorm_zero : criticalNorm (0 : Field) = 0 := by
  simp [criticalNorm]

theorem smoothDatum_zero : SmoothDatum (0 : Field) := by
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun _ : Vec => (0 : Vec))
    exact contDiff_const
  · simp [MeanZero]
  · intro x
    simp [divergence, coordinatePartial]

theorem zero_mem_K {ν C3 : ℝ} (hν : 0 < ν) (hC3 : 0 < C3) :
    (0 : Field) ∈ K ν C3 := by
  apply (mem_K_iff hC3 (0 : Field)).mpr
  refine ⟨smoothDatum_zero, ?_, ?_⟩
  · simp [FiniteCriticalNorm]
  · simpa using hν

theorem K_nonempty {ν C3 : ℝ} (hν : 0 < ν) (hC3 : 0 < C3) :
    (K ν C3).Nonempty := ⟨0, zero_mem_K hν hC3⟩

def zeroDatum (ν C3 : ℝ) (hν : 0 < ν) (hC3 : 0 < C3) : Datum ν C3 :=
  ⟨0, zero_mem_K hν hC3⟩

theorem datum_nonempty {ν C3 : ℝ} (hν : 0 < ν) (hC3 : 0 < C3) :
    Nonempty (Datum ν C3) := ⟨zeroDatum ν C3 hν hC3⟩

instance datumInhabited (ν C3 : ℝ) [Fact (0 < ν)] [Fact (0 < C3)] :
    Inhabited (Datum ν C3) := ⟨zeroDatum ν C3 Fact.out Fact.out⟩

end CInfSigmaZeroSmall
end

#print axioms CInfSigmaZeroSmall.frequency_nonneg
#print axioms CInfSigmaZeroSmall.criticalDensity_nonneg
#print axioms CInfSigmaZeroSmall.criticalNorm_nonneg
#print axioms CInfSigmaZeroSmall.criticalMass_toReal
#print axioms CInfSigmaZeroSmall.criticalNorm_eq_sqrt_tsum
#print axioms CInfSigmaZeroSmall.criticalMass_ne_top_of_finite
#print axioms CInfSigmaZeroSmall.summable_criticalDensity_of_finite
#print axioms CInfSigmaZeroSmall.finite_of_summable_criticalDensity
#print axioms CInfSigmaZeroSmall.finiteCriticalNorm_iff_summable
#print axioms CInfSigmaZeroSmall.mem_K_iff
#print axioms CInfSigmaZeroSmall.C_INF_SIGMA_ZERO_SMALL_CLASS_EXACT
#print axioms CInfSigmaZeroSmall.smooth_of_mem_K
#print axioms CInfSigmaZeroSmall.finite_of_mem_K
#print axioms CInfSigmaZeroSmall.summable_of_mem_K
#print axioms CInfSigmaZeroSmall.criticalNorm_lt_of_mem_K
#print axioms CInfSigmaZeroSmall.smallness_of_mem_K
#print axioms CInfSigmaZeroSmall.viscosity_pos_of_mem_K
#print axioms CInfSigmaZeroSmall.coercivity_of_mem_K
#print axioms CInfSigmaZeroSmall.K_mono_viscosity
#print axioms CInfSigmaZeroSmall.fourierCoeff_zero
#print axioms CInfSigmaZeroSmall.criticalDensity_zero
#print axioms CInfSigmaZeroSmall.criticalMass_zero
#print axioms CInfSigmaZeroSmall.criticalSize_zero
#print axioms CInfSigmaZeroSmall.criticalNorm_zero
#print axioms CInfSigmaZeroSmall.smoothDatum_zero
#print axioms CInfSigmaZeroSmall.zero_mem_K
#print axioms CInfSigmaZeroSmall.K_nonempty
#print axioms CInfSigmaZeroSmall.datum_nonempty
