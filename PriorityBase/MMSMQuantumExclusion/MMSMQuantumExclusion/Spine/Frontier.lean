import MMSMQuantumExclusion.Spine.Selection

/-!
BX43. First treat the glued model itself. Then transfer to an independently
specified native model by a trace-preserving map out of the glued witnesses.
-/

open MeasureTheory Set BTierLeanTreeMirror
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
set_option autoImplicit false

namespace MMSMQuantumExclusion

universe u v w z

namespace Charts

variable {D : Type u} {U : Evolution D} (C : Charts.{u,v,w} U)
  {ν : MMSM.RealViscosity}

theorem domain_eq_image (h : U.Calibrated ν) :
    regularityDomain (U.action ν) = C.model.admitted :=
  (U.identify h).trans C.image.symm

theorem failure_mass [MeasurableSpace D] (μ : Measure D) (h : U.Calibrated ν) :
    μ (C.model.admitted)ᶜ = defect μ (U.action ν) := by
  change μ (C.model.admitted)ᶜ = μ (regularityDomain (U.action ν))ᶜ
  rw [C.domain_eq_image h]

theorem cell_iff [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
    (h : U.Calibrated ν) (hm : ∀ n, MeasurableSet (U.survives n)) :
    ZeroDefect μ (U.action ν) ↔ MMSM.FrontierAt μ C.model := by
  have he := frontier_iff_quantum_exclusion_and_null_gap μ C.model (U.action ν)
    (U.identify h) (C.measurable_image hm) C.readout_sound
  constructor
  · intro hz
    exact he.mpr ⟨hz, by rw [C.empty_gap, measure_empty]⟩
  · intro hf
    exact (he.mp hf).1

/-- An independent native representation must accept the glued witnesses
with their original data. No probability appears in this input. -/
structure Transfer (M : MMSM.Model.{u,z} D) where
  physical : M.regular = U.regular
  encode : C.Global → M.Witness
  read_encode : ∀ x, M.trace (encode x) = x.initial

theorem transferred_image (M : MMSM.Model.{u,z} D) (T : C.Transfer M)
    (native : MMSM.NativeSpine M) : M.admitted = C.model.admitted := by
  apply Set.Subset.antisymm
  · rw [C.image, ← T.physical]
    exact native.soundness
  · intro a ha
    change ∃ x : C.Global, x.initial = a at ha
    obtain ⟨x, hx⟩ := ha
    exact ⟨T.encode x, (T.read_encode x).trans hx⟩

theorem transferred_gap (M : MMSM.Model.{u,z} D) (T : C.Transfer M)
    (native : MMSM.NativeSpine M) : M.regular \ M.admitted = ∅ := by
  rw [C.transferred_image M T native, T.physical]
  exact C.empty_gap

end Charts

variable (D : MMSM.Case → Type u) [∀ i, MeasurableSpace (D i)]
  (μ : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (μ i)]
  (U : ∀ i, MMSM.RealViscosity → Evolution (D i))
  (C : ∀ i ν, Charts.{u,v,w} (U i ν))

/-- The project bridge with an external native model. A transfer is required
when the target representation is independently fixed. -/
theorem native_iff (M : ∀ i, MMSM.RealViscosity → MMSM.Model.{u,z} (D i))
    (native : ∀ i ν, MMSM.NativeSpine (M i ν))
    (T : ∀ i ν, (C i ν).Transfer (M i ν))
    (h : ∀ i ν, (U i ν).Calibrated ν)
    (hm : ∀ i ν n, MeasurableSet ((U i ν).survives n)) :
    CX_quantum_exclusion D μ U ↔ MMSM.MMSM D μ M := by
  have hA : ∀ i ν, MeasurableSet (M i ν).admitted := by
    intro i ν
    rw [(C i ν).transferred_image (M i ν) (T i ν) (native i ν)]
    exact (C i ν).measurable_image (hm i ν)
  have he := MMSM.MMSM_iff_quantum_exclusion_and_null_gap D μ M
    (fun i ν => (U i ν).action ν) native hA
    (fun i ν => ((U i ν).identify (h i ν)).trans (T i ν).physical.symm)
  constructor
  · intro hz
    refine he.mpr ⟨hz, ?_⟩
    intro i ν
    rw [(C i ν).transferred_gap (M i ν) (T i ν) (native i ν), measure_empty]
  · intro hf
    exact (he.mp hf).1

end MMSMQuantumExclusion
