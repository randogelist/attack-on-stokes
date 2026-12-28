import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Analysis.Complex.Norm
import MMSMPhysical.TotalAction.Compact.Spine.Native
import MMSMPhysical.TotalAction.Compact.Spine.Carrier

/-! The two concrete real inner-product spaces, in native frequencies.
Their definitions and spectral calculus are independent of any PDE. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false
open BTierLeanTreeMirror MMSMQuantumExclusion ModifiedNSE
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ContDiff

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
open Native CXCore

namespace Fixed

def lattice (d : ℕ) : Frequencies (Mode d) d where
  σ := Measure.count
  κ := fun x j => (2 * Real.pi) * (x j : ℝ)
  ω := fun x => 2 * Real.pi * Real.sqrt (latticeSq x : ℝ)
  measurable := measurable_of_countable _
  even := by
    intro x
    simp only [latticeSq, Pi.neg_apply, neg_sq]

def continuum (d : ℕ) : Frequencies (Euclidean.Space d) d where
  σ := ENNReal.ofReal (Euclidean.inverseVolumeFactor d) • volume
  κ := fun x j => x j
  ω := fun x => ‖x‖
  measurable := continuous_norm.measurable
  even := fun x => by rw [norm_neg]

abbrev T (d : ℕ) := ↥((lattice d).core)
abbrev W (d : ℕ) := ↥((continuum d).core)

def H : MMSM.Case → Type
  | (d,.torus) => T d.val
  | (d,.wholeSpace) => W d.val

instance normed : ∀ i : MMSM.Case, NormedAddCommGroup (H i)
  | (d,.torus) => inferInstanceAs (NormedAddCommGroup (T d.val))
  | (d,.wholeSpace) => inferInstanceAs (NormedAddCommGroup (W d.val))

instance innerSpace : ∀ i : MMSM.Case, InnerProductSpace ℝ (H i)
  | (d,.torus) => inferInstanceAs (InnerProductSpace ℝ (T d.val))
  | (d,.wholeSpace) => inferInstanceAs (InnerProductSpace ℝ (W d.val))

def spec : ∀ i : MMSM.Case, Calculus (H i)
  | (d,.torus) => (lattice d.val).calculus
  | (d,.wholeSpace) => (continuum d.val).calculus

theorem lattice_weight {d : ℕ} (k : Mode d) :
    |(lattice d).ω k| ^ (d-1) = frequencyWeight k := by
  change |2 * Real.pi * Real.sqrt (latticeSq k : ℝ)| ^ (d-1) =
    (2 * Real.pi * Real.sqrt (latticeSq k : ℝ)) ^ (d-1)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * Real.sqrt (latticeSq k : ℝ))]

theorem lattice_charge {d : ℕ} (f : T d) :
    (lattice d).calculus.moment (d-1) f =
      ∫ k, frequencyWeight k * ‖f.val k‖ ^ 2 ∂Measure.count := by
  have he := (lattice d).moment (d-1) f
  simp only [lattice_weight] at he
  exact he

/-- The selected L² representative on the counting measure agrees at
every point with its regular representative. -/
theorem lattice_zero {d : ℕ} (f : T d) : f.val 0 = 0 := by
  obtain ⟨g,hg,hr⟩ := f.property
  have he : ∀ᵐ k ∂Measure.count, f.val k = g k := hg
  exact (Measure.ae_count_iff.mp he 0).trans hr.zero

theorem lattice_series {d : ℕ} (v : Physical.Field d) (f : T d)
    (hf : ∀ k j, f.val k j = Physical.coeff v k j) :
    HasSum (fun k : Mode d => if k = 0 then (0 : ℝ) else
      ∑ j : Fin d, frequencyWeight k * Complex.normSq (Physical.coeff v k j))
      ((lattice d).calculus.moment (d-1) f) := by
  let w : Mode d → ℝ := fun k => frequencyWeight k * ‖f.val k‖ ^ 2
  have hi : Integrable w Measure.count := by
    have hu : Integrable (fun k => |(lattice d).ω k| ^ (d-1) * ‖f.val k‖ ^ 2)
        Measure.count := (lattice d).range.moment_integrable (d-1) f
    simpa only [lattice_weight,w] using hu
  have hs : Summable w := (integrable_count_iff.mp hi).of_norm
  have he : (fun k : Mode d => if k = 0 then (0 : ℝ) else
      ∑ j : Fin d, frequencyWeight k * Complex.normSq (Physical.coeff v k j)) = w := by
    funext k
    by_cases h : k = 0
    · subst k
      simp only [if_pos rfl,w,lattice_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    · rw [if_neg h]
      simp only [w,EuclideanSpace.norm_sq_eq,hf,Complex.normSq_eq_norm_sq,Finset.mul_sum]
  rw [he,lattice_charge]
  change HasSum w (∫ k, w k ∂Measure.count)
  rw [integral_countable hi]
  simpa only [count_real_singleton,one_smul] using hs.hasSum

/-- The continuous measure is already expressed in angular coordinates.
No change of representative through a dilation is needed in this proof. -/
theorem angular_moment {d : ℕ} (j : ℕ) (f : W d) (v : Euclidean.Spectrum d)
    (hv : ∀ᵐ ξ ∂volume, ∀ i, f.val ξ i = v ξ i) :
    (continuum d).calculus.moment j f = (Euclidean.spectralMoment j v).toReal := by
  let a := ENNReal.ofReal (Euclidean.inverseVolumeFactor d)
  let g : Euclidean.Space d → ℝ := fun ξ => |‖ξ‖| ^ j * ‖f.val ξ‖ ^ 2
  have hi : Integrable g (a • volume) := (continuum d).range.moment_integrable j f
  have hp : (0 : Euclidean.Space d → ℝ) ≤ᵐ[a • volume] g :=
    Eventually.of_forall fun x => mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  rw [(continuum d).moment]
  change (∫ x, g x ∂(a • volume)) = _
  rw [integral_eq_lintegral_of_nonneg_ae hp hi.aestronglyMeasurable,
    lintegral_smul_measure,smul_eq_mul,Euclidean.spectralMoment]
  apply congrArg ENNReal.toReal
  apply congrArg (fun z : ℝ≥0∞ => a * z)
  apply lintegral_congr_ae
  filter_upwards [hv] with ξ h
  change ENNReal.ofReal (|‖ξ‖| ^ j * ‖f.val ξ‖ ^ 2) = _
  rw [abs_of_nonneg (norm_nonneg ξ), ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _),
    EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [h]

/-- Exactly the non-spectral part of the spatial model. -/
structure Operators (i : MMSM.Case) where
  B : H i →ₗ[ℝ] H i →ₗ[ℝ] H i
  test : Set (H i)
  core : TestCore test
  order : ℕ
  C : ℝ
  Cnn : 0 ≤ C
  product : ∀ f g, ‖B f g‖ ≤
    C * Real.sqrt ((spec i).moment 0 f + (spec i).moment order f) *
      Real.sqrt ((spec i).moment 2 g)
  boundary : ∀ f g, BoundaryLimit ⟪g,B f g⟫

def Operators.model {i : MMSM.Case} (o : Operators i) : Model (H i) :=
  ⟨spec i,o.B,o.test,o.core,o.order,o.C,o.Cnn,o.product,o.boundary⟩

/-- Only domain analysis is supplied here. The underlying submodule
and every radial multiplier are fixed in the definition. -/
structure Analysis where
  ops : ∀ i, Operators i
  torus : ∀ i : MMSM.Case, Cell.LocalData i.1.val (ops (i.1,.torus)).model
  whole : ∀ i : MMSM.Case, Euclid.LocalData i.1.val (ops (i.1,.wholeSpace)).model
  torusCoeff : ∀ i v, (torus i).chart.vel v →
    ∀ k j, ((torus i).chart.lift v : T i.1.val).val k j = Physical.coeff v k j
  wholeCoeff : ∀ i v, (whole i).chart.vel v → ∀ h : Euclidean.FiniteSlice v,
    ∀ᵐ ξ ∂volume, ∀ j, ((whole i).chart.lift v : W i.1.val).val ξ j =
      Euclidean.angularFourier v h ξ j

def Analysis.atlas (a : Analysis) : Atlas H where
  model := fun i => (a.ops i).model
  torus i := ⟨a.torus i, fun v hv => lattice_series v _ (a.torusCoeff i v hv)⟩
  whole i := ⟨a.whole i, fun v hv h j =>
    angular_moment j _ (Euclidean.angularFourier v h) (a.wholeCoeff i v hv h)⟩

end Fixed
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
