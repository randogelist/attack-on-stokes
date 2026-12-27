import MMSMPhysical.LocalNative.PWBridges.main
import MMSMPhysical.LocalNative.PWBridges.Native.Spine.Assembly

/-! Native witness of the r4 AnalyticData interface. The existence
statement is local in time. The global implication keeps the original
quantum exclusion premise for precisely the selected flows and law. -/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.PWBridges.Native
open CXCore Deterministic

theorem main : Nonempty AnalyticData :=
  ⟨analyticData⟩

theorem physical_and_whole : Nonempty PhysicalTests ∧ WholeFacts :=
  PWBridges.main analyticData

theorem inputs_nonempty : Nonempty Inputs :=
  PWBridges.inputs_nonempty analyticData

theorem start (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i) :
    ∃ H : ℝ, 0 < H ∧ ∃ u p, Solves i ν a u p H :=
  PWBridges.start analyticData i ν a

theorem equivalence (L : Laws) :
    MMSM.MMSM Data (law L) analysis.selected ↔
      CX_quantum_exclusion Data (law L) (profile analysis.nativeFlows) :=
  PWBridges.equivalence analyticData L

theorem of_exclusion (L : Laws)
    (cx : CX_quantum_exclusion Data (law L) (profile analysis.nativeFlows)) :
    MMSM.MMSM Data (law L) analysis.selected :=
  (equivalence L).mpr cx

end MMSMPhysical.LocalNative.PWBridges.Native
end
