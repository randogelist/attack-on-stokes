import BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.Certificates
import BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.Observations

/-!
# MMSM at infinitesimal QF time

This module closes the logical interconnection around the zero-germ theorem.
For one cell, a sound measurable MMSM frontier is equivalent to full mass of
the canonical infinitesimal-QF/positive-time-strong preimage together with the
already explicit null selected-representation gap. The final theorem assembles
that equivalence across every registered finite dimension, both domains, and
every positive viscosity.

No theorem here constructs the native action criterion, the fixed Gaussian
law, a zero-defect estimate, or the selected representation gap.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime

universe u v w

/-- One-cell frontier criterion expressed through positive-time strong
regularity. -/
theorem frontier_iff_positiveTimeStrong_full_mass_and_null_gap
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (M : MMSM.Model.{u,w} D) (B : QFActionBridge D E)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity B.action n))
    (hregular :
      B.evolution ⁻¹' positiveTimeStrongSet B.provider = M.regular)
    (hA : MeasurableSet M.admitted)
    (hsound : M.admitted ⊆ M.regular) :
    MMSM.FrontierAt μ M ↔
      μ (B.evolution ⁻¹' positiveTimeStrongSet B.provider) = 1 ∧
      μ (M.regular \ M.admitted) = 0 := by
  have haction : regularityDomain B.action = M.regular :=
    (actionDomain_eq_positiveTimeStrongPreimage B).trans hregular
  have hfrontier :
      MMSM.FrontierAt μ M ↔
        ZeroDefect μ B.action ∧ μ (M.regular \ M.admitted) = 0 :=
    frontier_iff_quantum_exclusion_and_null_gap
      μ M B.action haction hA hsound
  constructor
  · intro h
    obtain ⟨hzero, hgap⟩ := hfrontier.1 h
    exact ⟨(zeroDefect_iff_full_positiveTimeStrongPreimage
      μ B hfinite).1 hzero, hgap⟩
  · rintro ⟨hfull, hgap⟩
    apply hfrontier.2
    exact ⟨(zeroDefect_iff_full_positiveTimeStrongPreimage
      μ B hfinite).2 hfull, hgap⟩

/-- The same one-cell frontier criterion expressed through infinitesimal-QF
admission. -/
theorem frontier_iff_infinitesimalQF_full_mass_and_null_gap
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (M : MMSM.Model.{u,w} D) (B : QFActionBridge D E)
    (hfinite : ∀ n, MeasurableSet (finiteRegularity B.action n))
    (hregular :
      B.evolution ⁻¹' infinitesimalQFSet B.provider = M.regular)
    (hA : MeasurableSet M.admitted)
    (hsound : M.admitted ⊆ M.regular) :
    MMSM.FrontierAt μ M ↔
      μ (B.evolution ⁻¹' infinitesimalQFSet B.provider) = 1 ∧
      μ (M.regular \ M.admitted) = 0 := by
  have haction : regularityDomain B.action = M.regular :=
    (actionDomain_eq_infinitesimalQFPreimage B).trans hregular
  have hfrontier :
      MMSM.FrontierAt μ M ↔
        ZeroDefect μ B.action ∧ μ (M.regular \ M.admitted) = 0 :=
    frontier_iff_quantum_exclusion_and_null_gap
      μ M B.action haction hA hsound
  constructor
  · intro h
    obtain ⟨hzero, hgap⟩ := hfrontier.1 h
    exact ⟨(zeroDefect_iff_full_infinitesimalQFPreimage
      μ B hfinite).1 hzero, hgap⟩
  · rintro ⟨hfull, hgap⟩
    apply hfrontier.2
    exact ⟨(zeroDefect_iff_full_infinitesimalQFPreimage
      μ B hfinite).2 hfull, hgap⟩

end BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime

namespace BTierLeanTreeMirror.MMSM

universe u v w

variable (D : Case → Type u) [∀ i, MeasurableSpace (D i)]
variable (μ : ∀ i, Measure (D i))
variable (M : ∀ i, RealViscosity → Model.{u,w} (D i))
variable (Evolution : ∀ i, RealViscosity → Type v)
variable (B : ∀ i ν,
  QUANTUM_EXCLUSION.InfinitesimalTime.QFActionBridge
    (D i) (Evolution i ν))

/-- All-cell MMSM is exactly full positive-time strong mass plus the null
selected-representation gap in every dimension/domain/viscosity cell. -/
theorem MMSM_iff_positiveTimeStrong_full_mass_and_null_gap
    [∀ i, IsProbabilityMeasure (μ i)]
    (native : ∀ i ν, NativeSpine (M i ν))
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (hfinite : ∀ i ν n,
      MeasurableSet (QUANTUM_EXCLUSION.finiteRegularity (B i ν).action n))
    (hregular : ∀ i ν,
      (B i ν).evolution ⁻¹'
          QUANTUM_EXCLUSION.InfinitesimalTime.positiveTimeStrongSet
            (B i ν).provider =
        (M i ν).regular) :
    MMSM D μ M ↔
      (∀ i ν,
        (μ i) ((B i ν).evolution ⁻¹'
          QUANTUM_EXCLUSION.InfinitesimalTime.positiveTimeStrongSet
            (B i ν).provider) = 1) ∧
      (∀ i ν,
        (μ i) ((M i ν).regular \ (M i ν).admitted) = 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i ν
      exact
        ((QUANTUM_EXCLUSION.InfinitesimalTime.frontier_iff_positiveTimeStrong_full_mass_and_null_gap
            (μ i) (M i ν) (B i ν) (hfinite i ν)
            (hregular i ν) (hA i ν)
            (NativeSpine.soundness (native i ν))).1 (h i ν)).1
    · intro i ν
      exact
        ((QUANTUM_EXCLUSION.InfinitesimalTime.frontier_iff_positiveTimeStrong_full_mass_and_null_gap
            (μ i) (M i ν) (B i ν) (hfinite i ν)
            (hregular i ν) (hA i ν)
            (NativeSpine.soundness (native i ν))).1 (h i ν)).2
  · rintro ⟨hfull, hgap⟩
    intro i ν
    exact
      (QUANTUM_EXCLUSION.InfinitesimalTime.frontier_iff_positiveTimeStrong_full_mass_and_null_gap
          (μ i) (M i ν) (B i ν) (hfinite i ν)
          (hregular i ν) (hA i ν)
          (NativeSpine.soundness (native i ν))).2
        ⟨hfull i ν, hgap i ν⟩

/-- All-cell MMSM is equivalently full infinitesimal-QF mass plus the same
null selected-representation gap. -/
theorem MMSM_iff_infinitesimalQF_full_mass_and_null_gap
    [∀ i, IsProbabilityMeasure (μ i)]
    (native : ∀ i ν, NativeSpine (M i ν))
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (hfinite : ∀ i ν n,
      MeasurableSet (QUANTUM_EXCLUSION.finiteRegularity (B i ν).action n))
    (hregular : ∀ i ν,
      (B i ν).evolution ⁻¹'
          QUANTUM_EXCLUSION.InfinitesimalTime.infinitesimalQFSet
            (B i ν).provider =
        (M i ν).regular) :
    MMSM D μ M ↔
      (∀ i ν,
        (μ i) ((B i ν).evolution ⁻¹'
          QUANTUM_EXCLUSION.InfinitesimalTime.infinitesimalQFSet
            (B i ν).provider) = 1) ∧
      (∀ i ν,
        (μ i) ((M i ν).regular \ (M i ν).admitted) = 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i ν
      exact
        ((QUANTUM_EXCLUSION.InfinitesimalTime.frontier_iff_infinitesimalQF_full_mass_and_null_gap
            (μ i) (M i ν) (B i ν) (hfinite i ν)
            (hregular i ν) (hA i ν)
            (NativeSpine.soundness (native i ν))).1 (h i ν)).1
    · intro i ν
      exact
        ((QUANTUM_EXCLUSION.InfinitesimalTime.frontier_iff_infinitesimalQF_full_mass_and_null_gap
            (μ i) (M i ν) (B i ν) (hfinite i ν)
            (hregular i ν) (hA i ν)
            (NativeSpine.soundness (native i ν))).1 (h i ν)).2
  · rintro ⟨hfull, hgap⟩
    intro i ν
    exact
      (QUANTUM_EXCLUSION.InfinitesimalTime.frontier_iff_infinitesimalQF_full_mass_and_null_gap
          (μ i) (M i ν) (B i ν) (hfinite i ν)
          (hregular i ν) (hA i ν)
          (NativeSpine.soundness (native i ν))).2
        ⟨hfull i ν, hgap i ν⟩

end BTierLeanTreeMirror.MMSM
