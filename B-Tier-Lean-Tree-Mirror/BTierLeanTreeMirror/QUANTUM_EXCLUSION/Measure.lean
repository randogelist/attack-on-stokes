import BTierLeanTreeMirror.QUANTUM_EXCLUSION.Core
import BTierLeanTreeMirror.NativeImports.Nativizer02.OuterNullCore
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# QUANTUM_EXCLUSION: the exceptional measure and its exact zero-defect criterion

The action is a function on data. The exceptional measure is the restriction
of the prescribed law to the bad set, and the defect is its total mass.
`QUANTUM_EXCLUSION` proves equivalences between zero defect, a zero exceptional
measure, full regularity mass, and null failure at every finite horizon.
It does not prove that these equivalent conditions hold for NSE.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION

universe u

/-- The prescribed law restricted to the exceptional event. -/
noncomputable def exclusionMeasure {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (A : ActionProfile D) : Measure D :=
  μ.restrict (badSet A)

/-- Total exceptional mass under the fixed law. -/
def defect {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (A : ActionProfile D) : ℝ≥0∞ :=
  μ (badSet A)

/-- The analytical closure condition; it is not supplied by this definition. -/
def ZeroDefect {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (A : ActionProfile D) : Prop :=
  defect μ A = 0

/-- With measurable finite-action events, restriction has the expected value
on every set, including sets not assumed measurable. -/
theorem exclusionMeasure_apply {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (A : ActionProfile D)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity A n)) (E : Set D) :
    exclusionMeasure μ A E = μ (E ∩ badSet A) :=
  Measure.restrict_apply' (measurable_badSet A hfinite)

theorem exclusionMeasure_le {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (A : ActionProfile D) :
    exclusionMeasure μ A ≤ μ :=
  Measure.restrict_le_self

theorem exclusionMeasure_univ {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (A : ActionProfile D) :
    exclusionMeasure μ A Set.univ = defect μ A :=
  Measure.restrict_apply_univ (badSet A)

theorem defect_le_one {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (A : ActionProfile D) :
    defect μ A ≤ 1 :=
  NativeImports.Nativizer02.ProbabilityMass.prob_le_one

theorem defect_ne_top {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (A : ActionProfile D) :
    defect μ A ≠ ∞ :=
  NativeImports.Nativizer02.ProbabilityMass.measure_ne_top μ (badSet A)

/-- Exact complement formula under the prescribed probability law. -/
theorem defect_eq_one_sub_mass {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (A : ActionProfile D)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity A n)) :
    defect μ A = 1 - μ (regularityDomain A) :=
  NativeImports.Nativizer02.ProbabilityMass.prob_compl_eq_one_sub₀
    (measurable_regularityDomain A hfinite).nullMeasurableSet

/-- Zero total exceptional mass is exactly the zero restricted measure. -/
theorem exclusionMeasure_eq_zero_iff {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (A : ActionProfile D) :
    exclusionMeasure μ A = 0 ↔ ZeroDefect μ A :=
  Measure.restrict_eq_zero

/-- The physical probability-one statement is exactly zero exceptional mass. -/
theorem zeroDefect_iff_full_regularityDomain {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (A : ActionProfile D)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity A n)) :
    ZeroDefect μ A ↔ μ (regularityDomain A) = 1 :=
  NativeImports.Nativizer02.ProbabilityMass.prob_compl_eq_zero_iff
    (measurable_regularityDomain A hfinite)

/-- A countable union of finite-horizon failures is null exactly when each
finite-horizon failure is null. No uniform-in-horizon action bound is needed. -/
theorem zeroDefect_iff_horizon_null {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (A : ActionProfile D) :
    ZeroDefect μ A ↔ ∀ n, μ {a | A n a = ∞} = 0 := by
  constructor
  · intro h n
    exact measure_mono_null (infiniteAction_subset_badSet A n) h
  · intro h
    change μ (badSet A) = 0
    rw [badSet_eq_iUnion]
    exact (NativeImports.Nativizer02.OuterNullCore.outerMeasure_iUnion_null_iff μ.toOuterMeasure).2 h

/-- Named B-Tier equivalence endpoint. It characterizes the missing closure;
it supplies no zero-defect estimate and no selected GGH representation. -/
theorem QUANTUM_EXCLUSION {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (A : ActionProfile D)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity A n)) :
    (exclusionMeasure μ A = 0 ↔ ZeroDefect μ A) ∧
      (ZeroDefect μ A ↔ μ (regularityDomain A) = 1) ∧
      (ZeroDefect μ A ↔ ∀ n, μ {a | A n a = ∞} = 0) :=
  ⟨exclusionMeasure_eq_zero_iff μ A,
    zeroDefect_iff_full_regularityDomain μ A hfinite,
    zeroDefect_iff_horizon_null μ A⟩

end BTierLeanTreeMirror.QUANTUM_EXCLUSION
