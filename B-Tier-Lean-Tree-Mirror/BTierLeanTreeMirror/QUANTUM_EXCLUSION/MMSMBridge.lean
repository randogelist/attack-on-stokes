import BTierLeanTreeMirror.QUANTUM_EXCLUSION.Certificates
import BTierLeanTreeMirror.MMSM.Frontier

/-!
# QUANTUM_EXCLUSION and MMSM

Physical zero defect gives full physical regularity under the fixed law.
MMSM additionally needs a null gap between physical regularity and the selected
global GGH trace image. These implications preserve that separate obligation.

The converse identifies precisely what a sound measurable MMSM frontier supplies.
No native PDE criterion, Gaussian law, zero-defect estimate, or representation
gap is constructed in this module. This is prepared, uncompiled B-Tier source.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION

universe u v

/-- Physical exclusion and a null selected-representation gap give coverage.
The action domain must first be identified with the model's physical regular set. -/
theorem coverage_of_quantum_exclusion {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : MMSM.Model.{u,v} D)
    (A : ActionProfile D)
    (hidentify : regularityDomain A = M.regular)
    (hzero : ZeroDefect μ A)
    (hgap : μ (M.regular \ M.admitted) = 0) :
    MMSM.CoverageRoute μ M := by
  have hfailure : μ M.regularᶜ = 0 := by
    rw [← hidentify]
    exact hzero
  have hregular : μ M.regular = 1 := by
    apply MMSM.full_of_null_gap μ (W := Set.univ) (A := M.regular) measure_univ
    rw [← Set.compl_eq_univ_sdiff]
    exact hfailure
  exact MMSM.full_of_null_gap μ hregular hgap

/-- Sound complete finite certificates provide the same coverage route when
their masses exhaust one at every horizon and the selected gap is null. -/
theorem coverage_of_certificate_exhaustion
    {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : MMSM.Model.{u,v} D)
    (A : ActionProfile D) (C : CertificateFamily D)
    (hidentify : regularityDomain A = M.regular)
    (hcomplete : C.SoundComplete A)
    (hregion : ∀ n j, MeasurableSet (C.region n j))
    (hshorten : Antitone C.horizon)
    (hfull : ∀ n, (⨆ N, μ (C.prefix n N)) = 1)
    (hgap : μ (M.regular \ M.admitted) = 0) :
    MMSM.CoverageRoute μ M :=
  coverage_of_quantum_exclusion μ M A hidentify
    ((C.zeroDefect_iff_prefix_full μ A hcomplete hregion hshorten).2 hfull) hgap

/-- With native soundness and admitted-event measurability supplied, the MMSM
frontier is exactly physical zero defect together with a null representation gap. -/
theorem frontier_iff_quantum_exclusion_and_null_gap
    {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : MMSM.Model.{u,v} D)
    (A : ActionProfile D)
    (hidentify : regularityDomain A = M.regular)
    (hA : MeasurableSet M.admitted)
    (hsound : M.admitted ⊆ M.regular) :
    MMSM.FrontierAt μ M ↔
      ZeroDefect μ A ∧ μ (M.regular \ M.admitted) = 0 := by
  constructor
  · intro h
    have hexceptions := MMSM.frontier_null_exceptions μ M h
    refine ⟨?_, hexceptions.2⟩
    change μ (regularityDomain A)ᶜ = 0
    rw [hidentify]
    exact hexceptions.1
  · rintro ⟨hzero, hgap⟩
    exact ⟨hA, hsound,
      coverage_of_quantum_exclusion μ M A hidentify hzero hgap⟩

end BTierLeanTreeMirror.QUANTUM_EXCLUSION

namespace BTierLeanTreeMirror.MMSM

universe u v

variable (D : Case → Type u) [∀ i, MeasurableSpace (D i)]
variable (μ : ∀ i, Measure (D i))
variable (M : ∀ i, RealViscosity → Model.{u,v} (D i))
variable (A : ∀ i, RealViscosity → QUANTUM_EXCLUSION.ActionProfile (D i))

/-- Assemble MMSM from physical zero defect in every cell and a null selected
gap. The law is indexed only by dimension/domain, never by viscosity or horizon. -/
theorem MMSM_of_quantum_exclusion
    [∀ i, IsProbabilityMeasure (μ i)]
    (native : ∀ i ν, NativeSpine (M i ν))
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (hidentify : ∀ i ν,
      QUANTUM_EXCLUSION.regularityDomain (A i ν) = (M i ν).regular)
    (hzero : ∀ i ν, QUANTUM_EXCLUSION.ZeroDefect (μ i) (A i ν))
    (hgap : ∀ i ν, (μ i) ((M i ν).regular \ (M i ν).admitted) = 0) :
    MMSM D μ M :=
  MMSM_of_routes D μ M native hA (fun i ν =>
    QUANTUM_EXCLUSION.coverage_of_quantum_exclusion
      (μ i) (M i ν) (A i ν) (hidentify i ν) (hzero i ν) (hgap i ν))

/-- Exact all-cell relationship between the two main package anchors.
This equivalence does not discharge either of the two nullity assertions. -/
theorem MMSM_iff_quantum_exclusion_and_null_gap
    [∀ i, IsProbabilityMeasure (μ i)]
    (native : ∀ i ν, NativeSpine (M i ν))
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (hidentify : ∀ i ν,
      QUANTUM_EXCLUSION.regularityDomain (A i ν) = (M i ν).regular) :
    MMSM D μ M ↔
      (∀ i ν, QUANTUM_EXCLUSION.ZeroDefect (μ i) (A i ν)) ∧
      (∀ i ν, (μ i) ((M i ν).regular \ (M i ν).admitted) = 0) := by
  constructor
  · intro h
    have hcell := fun i ν =>
      (QUANTUM_EXCLUSION.frontier_iff_quantum_exclusion_and_null_gap
        (μ i) (M i ν) (A i ν) (hidentify i ν) (hA i ν)
        (NativeSpine.soundness (native i ν))).1 (h i ν)
    exact ⟨fun i ν => (hcell i ν).1, fun i ν => (hcell i ν).2⟩
  · rintro ⟨hzero, hgap⟩
    exact MMSM_of_quantum_exclusion D μ M A native hA hidentify hzero hgap

end BTierLeanTreeMirror.MMSM
