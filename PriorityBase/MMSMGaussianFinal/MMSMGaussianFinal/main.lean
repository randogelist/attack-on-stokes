import MMSMGaussianFinal.Spine.Windows
import MMSMGaussianFinal.Spine.Qualitative

/-!
# Conditional MMSM endpoint for review

Use the repository's MMSM target and action profiles. Neither the
small-rotation test nor a selected null gap belongs to the provider record.
No assertion here supplies native NSE providers or a Gaussian decay estimate.
-/

open Filter MeasureTheory GGHGaussianEmporer
open BTierLeanTreeMirror
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped Topology
set_option autoImplicit false

namespace MMSMGaussianFinal

universe u v w

/-- The probability measures are indexed only by dimension and domain.
For the physical application these must be the prescribed Gaussian laws.
The model and action may also depend on positive viscosity. -/
structure Providers (D : MMSM.Case → Type u)
    [∀ i, MeasurableSpace (D i)] [∀ i, AddCommGroup (D i)] [∀ i, Module ℝ (D i)]
    (μ : ∀ i, Measure (D i))
    (M : ∀ i, MMSM.RealViscosity → MMSM.Model.{u,v} (D i))
    (A : ∀ i, MMSM.RealViscosity → ActionProfile (D i)) where
  native : ∀ i ν, MMSM.NativeSpine (M i ν)
  measurable : ∀ i ν, MeasurableSet (M i ν).admitted
  identify : ∀ i ν, regularityDomain (A i ν) = (M i ν).regular
  inputs : ∀ i ν n, Inputs (μ i) (finiteRegularity (A i ν) n)

/-- Independent alternative to Providers. The mixing law is chosen once
per dimension and domain. Only the local admission data vary with ν and n. -/
structure LocalProviders (D : MMSM.Case → Type u)
    [∀ i, MeasurableSpace (D i)] [∀ i, AddCommGroup (D i)] [∀ i, Module ℝ (D i)]
    (μ : ∀ i, Measure (D i))
    (M : ∀ i, MMSM.RealViscosity → MMSM.Model.{u,v} (D i))
    (A : ∀ i, MMSM.RealViscosity → ActionProfile (D i)) where
  native : ∀ i ν, MMSM.NativeSpine (M i ν)
  measurable : ∀ i ν, MeasurableSet (M i ν).admitted
  identify : ∀ i ν, regularityDomain (A i ν) = (M i ν).regular
  law : ∀ i, MixLaw (μ i)
  ball : ∀ i ν n, LocalBall (μ i) (finiteRegularity (A i ν) n)

variable (D : MMSM.Case → Type u)
  [∀ i, MeasurableSpace (D i)] [∀ i, AddCommGroup (D i)] [∀ i, Module ℝ (D i)]
  (μ : ∀ i, Measure (D i))
  (M : ∀ i, MMSM.RealViscosity → MMSM.Model.{u,v} (D i))
  (A : ∀ i, MMSM.RealViscosity → ActionProfile (D i))

/-- Exact all-cell criterion. The physical and representation obligations
remain separate. No common exceptional set over all viscosities is taken. -/
theorem main [∀ i, IsProbabilityMeasure (μ i)] (P : Providers D μ M A) :
    MMSM.MMSM D μ M ↔
      (∀ i ν, RotationTest (μ i) (A i ν)) ∧
      (∀ i ν, (μ i) ((M i ν).regular \ (M i ν).admitted) = 0) := by
  rw [MMSM.MMSM_iff_quantum_exclusion_and_null_gap D μ M A
    P.native P.measurable P.identify]
  constructor
  · rintro ⟨hzero, hgap⟩
    exact ⟨fun i ν => (zero_iff_rotation (μ i) (A i ν) (P.inputs i ν)).mp
      (hzero i ν), hgap⟩
  · rintro ⟨htest, hgap⟩
    exact ⟨fun i ν => (zero_iff_rotation (μ i) (A i ν) (P.inputs i ν)).mpr
      (htest i ν), hgap⟩

/-- Alternative exact endpoint using only the two bounds for full resampling.
No angular stationarity, small-angle limit or Mehler estimate is needed. -/
theorem iff_resampling [∀ i, IsProbabilityMeasure (μ i)]
    (native : ∀ i ν, MMSM.NativeSpine (M i ν))
    (meas : ∀ i ν, MeasurableSet (M i ν).admitted)
    (identify : ∀ i ν, regularityDomain (A i ν) = (M i ν).regular)
    (p : ∀ i ν n, ResamplingBounds (μ i) (finiteRegularity (A i ν) n)) :
    MMSM.MMSM D μ M ↔
      (∀ i ν n, response (μ i) (finiteRegularity (A i ν) n) 1 = 0) ∧
      (∀ i ν, (μ i) ((M i ν).regular \ (M i ν).admitted) = 0) := by
  rw [MMSM.MMSM_iff_quantum_exclusion_and_null_gap D μ M A native meas identify]
  constructor
  · rintro ⟨hzero, hgap⟩
    exact ⟨fun i ν => (zero_iff_resampling (μ i) (A i ν) (p i ν)).mp
      (hzero i ν), hgap⟩
  · rintro ⟨htest, hgap⟩
    exact ⟨fun i ν => (zero_iff_resampling (μ i) (A i ν) (p i ν)).mpr
      (htest i ν), hgap⟩

/-- Sufficient spectral version. The Mehler estimate and high-degree
decay apply separately at every fixed horizon. -/
theorem from_blocks [∀ i, IsProbabilityMeasure (μ i)] (P : Providers D μ M A)
    (B : MMSM.Case → MMSM.RealViscosity → ℕ → ℕ → ℝ)
    (hm : ∀ i ν n, Dyadic.MehlerBound (B i ν n)
      (response (μ i) (finiteRegularity (A i ν) n)))
    (decay : ∀ i ν n, Tendsto (Dyadic.scaled (B i ν n)) atTop (𝓝 0))
    (gap : ∀ i ν, (μ i) ((M i ν).regular \ (M i ν).admitted) = 0) :
    MMSM.MMSM D μ M := by
  refine (MMSMGaussianFinal.main D μ M A P).mpr ⟨?_, gap⟩
  exact fun i ν => rotation_of_blocks (μ i) (A i ν) (P.inputs i ν)
    (B i ν) (hm i ν) (decay i ν)

/-- Optional window version. A selected trace restricts to every window.
The reverse implication still requires almost-sure global realization. -/
theorem iff_windows [∀ i, IsProbabilityMeasure (μ i)] (P : Providers D μ M A)
    (W : ∀ i, MMSM.RealViscosity → MMSM.Windows.{u,w} (D i))
    (restricts : ∀ i ν, (M i ν).admitted ⊆ (W i ν).allAdmitted) :
    MMSM.MMSM D μ M ↔
      ∀ i ν, RotationTest (μ i) (A i ν) ∧ WindowGaps (μ i) (M i ν) (A i ν) (W i ν) := by
  have cell (i : MMSM.Case) (ν : MMSM.RealViscosity) :=
    cell_iff_windows (μ i) (M i ν) (A i ν) (W i ν) (P.identify i ν)
      (P.measurable i ν) (MMSM.NativeSpine.soundness (P.native i ν))
      (P.inputs i ν) (restricts i ν)
  constructor
  · exact fun h i ν => (cell i ν).mp (h i ν)
  · exact fun h i ν => (cell i ν).mpr (h i ν)

/-- Exact three-draw endpoint from nonsingular mixing and small-data admission.
The null statement is interpreted using the given measure on arbitrary sets. -/
theorem iff_combination [∀ i, IsProbabilityMeasure (μ i)] (P : LocalProviders D μ M A) :
    MMSM.MMSM D μ M ↔
      (∀ i ν n, threeLaw (μ i) (failure (finiteRegularity (A i ν) n)) = 0) ∧
      (∀ i ν, (μ i) ((M i ν).regular \ (M i ν).admitted) = 0) := by
  rw [MMSM.MMSM_iff_quantum_exclusion_and_null_gap D μ M A
    P.native P.measurable P.identify]
  exact and_congr (forall_congr' fun i => forall_congr' fun ν =>
    zero_iff_combination (μ i) (A i ν) (P.law i) (P.ball i ν)) Iff.rfl

/-- Exact complete-resampling endpoint. No Mass, ResamplingBounds, angular
stationarity or decay assumption occurs in this equivalence. -/
theorem iff_local_resampling [∀ i, IsProbabilityMeasure (μ i)]
    (P : LocalProviders D μ M A)
    (meas : ∀ i ν n, MeasurableSet (finiteRegularity (A i ν) n)) :
    MMSM.MMSM D μ M ↔
      (∀ i ν n, response (μ i) (finiteRegularity (A i ν) n) 1 = 0) ∧
      (∀ i ν, (μ i) ((M i ν).regular \ (M i ν).admitted) = 0) := by
  rw [MMSM.MMSM_iff_quantum_exclusion_and_null_gap D μ M A
    P.native P.measurable P.identify]
  exact and_congr (forall_congr' fun i => forall_congr' fun ν =>
    zero_iff_local_resampling (μ i) (A i ν) (P.law i) (P.ball i ν)
      (meas i ν)) Iff.rfl

/-- The small-angle test remains sufficient without the quantitative Mass
record. Only step integrability and stationarity are added for the telescope. -/
theorem from_local_rotation [∀ i, IsProbabilityMeasure (μ i)]
    (P : LocalProviders D μ M A)
    (meas : ∀ i ν n, MeasurableSet (finiteRegularity (A i ν) n))
    (steps : ∀ i ν n, Steps (μ i) (finiteRegularity (A i ν) n))
    (test : ∀ i ν, RotationTest (μ i) (A i ν))
    (gap : ∀ i ν, (μ i) ((M i ν).regular \ (M i ν).admitted) = 0) :
    MMSM.MMSM D μ M := by
  refine (iff_local_resampling D μ M A P meas).mpr ⟨?_, gap⟩
  exact fun i ν n => (steps i ν n).complete_zero (test i ν n)

/-- Sufficient spectral test using the local hypotheses. The analytic
decay remains an explicit obligation at every finite horizon. -/
theorem from_local_blocks [∀ i, IsProbabilityMeasure (μ i)]
    (P : LocalProviders D μ M A)
    (meas : ∀ i ν n, MeasurableSet (finiteRegularity (A i ν) n))
    (steps : ∀ i ν n, Steps (μ i) (finiteRegularity (A i ν) n))
    (B : MMSM.Case → MMSM.RealViscosity → ℕ → ℕ → ℝ)
    (hm : ∀ i ν n, Dyadic.MehlerBound (B i ν n)
      (response (μ i) (finiteRegularity (A i ν) n)))
    (decay : ∀ i ν n, Tendsto (Dyadic.scaled (B i ν n)) atTop (𝓝 0))
    (gap : ∀ i ν, (μ i) ((M i ν).regular \ (M i ν).admitted) = 0) :
    MMSM.MMSM D μ M := by
  refine (iff_local_resampling D μ M A P meas).mpr ⟨?_, gap⟩
  exact fun i ν n => (steps i ν n).complete_zero_of_blocks (hm i ν n) (decay i ν n)

end MMSMGaussianFinal
