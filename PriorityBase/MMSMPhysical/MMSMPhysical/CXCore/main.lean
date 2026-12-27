import MMSMPhysical.CXCore.Spine.Local
import MMSMPhysical.CXCore.Spine.Reduction
import MMSMPhysical.CXCore.Spine.Synthesis

/-!
MMSM_ALL_DIMENSIONS_BOTH_DOMAINS under the original explicit CX.
The Sobolev and physical input LocalAnalysis remains to be instantiated.
The fixed law may be prescribed and is always the law used in CX.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false

namespace MMSMPhysical.CXCore

namespace LocalAnalysis

variable (A : LocalAnalysis)

def nativeFlows : Flows := flows A.theory.windows

def nativeGraphs : GraphFamily A.nativeFlows :=
  family A.theory.windows A.solvers A.slabs

def selected := selection A.nativeGraphs

theorem finite_action (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ) (a : Data i) :
    (profile A.nativeFlows i ν).action ν n a ≠ ∞ ↔
      ((n + 1 : ℕ) : ℝ≥0∞) < duration i ν a :=
  restart_calibrated (A.nativeFlows i ν) (A.solvers i ν).restart n a

theorem trace_eq (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    (A.selected i ν).admitted = Regular i ν := (A.nativeGraphs i ν).image

theorem action_eq (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    regularityDomain ((profile A.nativeFlows i ν).action ν) = Regular i ν :=
  action_domain A.theory.windows A.solvers i ν

theorem trace_windows (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    (A.selected i ν).admitted =
      ⋂ n : ℕ, {a : Data i | (profile A.nativeFlows i ν).action ν n a ≠ ∞} := by
  rw [A.trace_eq, (A.nativeFlows i ν).regular_eq]
  ext a
  rw [(A.nativeFlows i ν).evolution.regular_iff_windows, Set.mem_iInter]
  exact forall_congr' fun n => (A.finite_action i ν n a).symm

theorem physical_path (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (z : (A.nativeGraphs i ν).charts.Global) (t : Time) :
    z.path t = (A.nativeFlows i ν).state z.initial t :=
  (A.nativeGraphs i ν).physical_path z t

/-- This is equality of restricted measures, before the CX assumption. -/
theorem exclusion_eq (L : Laws) (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    exclusionMeasure (law L i) ((profile A.nativeFlows i ν).action ν) =
      (law L i).restrict (A.selected i ν).admittedᶜ :=
  excluded_measure L A.theory.windows A.solvers A.slabs i ν

/-- Reuse an earlier physical profile when its action is calibrated.
The law and the original definition of badSet are unchanged. -/
theorem transport (L : Laws) (F : Flows)
    (h : ∀ i ν, (F i ν).evolution.Calibrated ν) :
    CX_quantum_exclusion Data (law L) (profile F) ↔
      CX_quantum_exclusion Data (law L) (profile A.nativeFlows) := by
  unfold CX_quantum_exclusion
  apply forall_congr'
  intro i
  apply forall_congr'
  intro ν
  have he : regularityDomain ((profile F i ν).action ν) = Regular i ν :=
    ((F i ν).evolution.identify (h i ν)).trans (F i ν).regular_eq.symm
  change law L i (regularityDomain ((profile F i ν).action ν))ᶜ = 0 ↔
    law L i (regularityDomain ((profile A.nativeFlows i ν).action ν))ᶜ = 0
  rw [he, A.action_eq]

theorem equivalence (L : Laws) :
    MMSM.MMSM Data (law L) A.selected ↔
      CX_quantum_exclusion Data (law L) (profile A.nativeFlows) :=
  iff_cx L A.theory.windows A.solvers A.slabs

end LocalAnalysis

/-- The selected representation is fixed before mass one is invoked. -/
theorem main (L : Laws) (A : LocalAnalysis)
    (cx : CX_quantum_exclusion Data (law L) (profile A.nativeFlows)) :
    MMSM.MMSM Data (law L) A.selected :=
  (A.equivalence L).mpr cx

theorem full_measure (L : Laws) (A : LocalAnalysis)
    (cx : CX_quantum_exclusion Data (law L) (profile A.nativeFlows))
    (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    MeasurableSet (A.selected i ν).admitted ∧
    (A.selected i ν).admitted = Regular i ν ∧
    (A.selected i ν).admitted = regularityDomain ((profile A.nativeFlows i ν).action ν) ∧
    law L i (A.selected i ν).admitted = 1 ∧ Dense (A.selected i ν).admitted :=
  ⟨(A.nativeGraphs i ν).measurable_admitted, A.trace_eq i ν,
    (A.trace_eq i ν).trans (A.action_eq i ν).symm, (main L A cx i ν).2.2,
    dense_frontier L A.theory.windows A.solvers A.slabs cx i ν⟩

/-- Only use this specialization when the law can be chosen freely.
The premise is about precisely the resulting rapid Gaussian family. -/
theorem free_choice (A : LocalAnalysis)
    (cx : CX_quantum_exclusion Data (law (laws freeSampler)) (profile A.nativeFlows)) :
    MMSM.MMSM Data (law (laws freeSampler)) A.selected :=
  main (laws freeSampler) A cx

/-- Keep the supplied T³ sample via an equality of actual pushforwards.
All other cells use the rapid choice in this specialization. -/
theorem with_registered_three (M : Modes (nativeGeometry dataComplete threeTorus))
    (X : (M.Index → ℝ) → Data threeTorus)
    (hX : ∀ᵐ ω ∂noise M.Index, HasSum (fun k => ω k • M.mode k) (X ω))
    (A : LocalAnalysis)
    (cx : CX_quantum_exclusion Data (law (laws (withThreeTorus M))) (profile A.nativeFlows)) :
    law (laws (withThreeTorus M)) threeTorus = (noise M.Index).map X ∧
    MMSM.MMSM Data (law (laws (withThreeTorus M))) A.selected :=
  ⟨withThreeTorus_law M X hX, main (laws (withThreeTorus M)) A cx⟩

/-- Any collection of prescribed laws needs exact agreement case by case. -/
theorem with_prescribed_laws (M : ∀ i, Modes (nativeGeometry dataComplete i))
    (μ : ∀ i, Measure (Data i)) (hμ : ∀ i, μ i = (M i).measure)
    (A : LocalAnalysis) (cx : CX_quantum_exclusion Data μ (profile A.nativeFlows)) :
    MMSM.MMSM Data μ A.selected := by
  have he : μ = law (laws (sampler (g := nativeGeometry dataComplete) M)) :=
    funext fun i => hμ i
  rw [he] at cx ⊢
  exact main (laws (sampler (g := nativeGeometry dataComplete) M)) A cx

end MMSMPhysical.CXCore
end
