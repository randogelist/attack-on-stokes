import MMSMPhysical.EmporerLink.Compact.main

/-! The compact set and every observation prefix are chosen before the
viscosity. The width threshold and finite centers may depend on it. -/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion Filter MeasureTheory
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MMSMPhysical.EmporerLink.Compact

def SharedTests (L : Laws) : Prop :=
  ∀ (i : MMSM.Case) (δ : Precision) (ν : MMSM.RealViscosity) (n : ℕ),
    ∀ᶠ N in atTop, ∃ T : Probes.Test (observations i) (L i) ν n N,
      T.accuracy = Probes.quarter δ ∧
        (L i).μ.map T.screen.observe T.screen.missed < δ.val / 2 ∧
        T.screen.upper (L i) < δ.val

theorem shared_of_cx (A : CXCore.LocalAnalysis) (L : Laws)
    (cx : CX_quantum_exclusion Data (law L) (profile A.nativeFlows)) :
    SharedTests L := by
  have hw := (MMSMQuantumExclusion.cx_iff_windows Data (law L) (profile A.nativeFlows)
    (fun i ν => CXCore.restart_calibrated (A.nativeFlows i ν) (A.solvers i ν).restart)).mp cx
  exact fun i δ ν n =>
    (observations i).fixed_accuracy (L i) (A.nativeGraphs i ν) n δ (hw i ν n)

theorem exhausts_of_shared (L : Laws) (h : SharedTests L) : Exhausts L := by
  intro i ν n δ hδ
  obtain ⟨_,T,_,_,ht⟩ := (h i ⟨δ,hδ⟩ ν n).exists
  exact ⟨T.screen,ht⟩

theorem shared_iff_cx (A : CXCore.LocalAnalysis) (L : Laws) :
    SharedTests L ↔ CX_quantum_exclusion Data (law L) (profile A.nativeFlows) :=
  ⟨fun h => (exhaustion_iff_cx A L).mp (exhausts_of_shared L h), shared_of_cx A L⟩

theorem shared_iff_mmsm (A : CXCore.LocalAnalysis) (L : Laws) :
    SharedTests L ↔ MMSM.MMSM Data (law L) A.selected :=
  (shared_iff_cx A L).trans (A.equivalence L).symm

end MMSMPhysical.EmporerLink.Compact
end
