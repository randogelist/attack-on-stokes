import MMSMPhysical.CXCore.main
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
Compact approximation for the given law in the original data topology.
Only finiteness of the measure enters the approximation argument.
-/

noncomputable section
open Filter MeasureTheory BTierLeanTreeMirror TopologicalSpace
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MMSMPhysical.EmporerLink

theorem native_t2 (i : MMSM.Case) : T2Space (Data i) :=
  CXCore.dataT2 i

/-- Use the complete translation-invariant uniformity of the native geometry. -/
theorem native_complete_metric (i : MMSM.Case) :
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Data i) := by
  let g := CXCore.nativeGeometry CXCore.dataComplete i
  letI : T2Space (Data i) := native_t2 i
  letI : SecondCountableTopology (Data i) := g.second
  letI : IsTopologicalAddGroup (Data i) := g.generates.topologicalAddGroup
  letI : UniformSpace (Data i) := IsTopologicalAddGroup.rightUniformSpace (Data i)
  letI : IsUniformAddGroup (Data i) := isUniformAddGroup_of_addCommGroup
  letI : CompleteSpace (Data i) := g.complete
  haveI : (𝓝 (0 : Data i)).IsCountablyGenerated := inferInstance
  haveI : (uniformity (Data i)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  exact inferInstance

/-- Approximate an open event from inside with a compact subset of that event. -/
theorem native_inner {i : MMSM.Case} (L : FixedLaw (Data i)) {U : Set (Data i)}
    (hU : IsOpen U) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ C : Set (Data i), C ⊆ U ∧ IsCompact C ∧ L.μ (U \ C) < ε := by
  letI : SecondCountableTopology (Data i) := CXCore.dataSecond i
  letI : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Data i) := native_complete_metric i
  letI : T2Space (Data i) := native_t2 i
  letI : IsProbabilityMeasure L.μ := L.prob
  exact hU.measurableSet.exists_isCompact_sdiff_lt (measure_ne_top L.μ U) hε.ne'

theorem native_tight {i : MMSM.Case} (L : FixedLaw (Data i)) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set (Data i), IsCompact K ∧ MeasurableSet K ∧ L.μ Kᶜ < ε := by
  letI : T2Space (Data i) := native_t2 i
  obtain ⟨K, _, hK, hsmall⟩ := native_inner L isOpen_univ ε hε
  refine ⟨K, hK, hK.isClosed.measurableSet, ?_⟩
  have hsub : Kᶜ ⊆ Set.univ \ K := fun a ha => ⟨Set.mem_univ a, ha⟩
  exact (measure_mono (μ := L.μ) hsub).trans_lt hsmall

/-- The actual continuous real linear probes separate distinct native data. -/
theorem native_separates {i : MMSM.Case} {a b : Data i} (h : a ≠ b) :
    ∃ f : Data i →L[ℝ] ℝ, f a ≠ f b := by
  obtain ⟨p, hp⟩ := CXCore.dataSeminorms i
  letI : T2Space (Data i) := native_t2 i
  letI : IsTopologicalAddGroup (Data i) := hp.topologicalAddGroup
  letI : ContinuousSMul ℝ (Data i) := hp.continuousSMul
  letI : LocallyConvexSpace ℝ (Data i) := hp.toLocallyConvexSpace
  obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) h
  exact ⟨f, hf⟩

end MMSMPhysical.EmporerLink
end
