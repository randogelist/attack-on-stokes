import MMSMPhysical.EmporerLink.Compact.Shared
import MMSMPhysical.LocalNative.Deterministic.PW.main

/-!
Emporer compact observations on the direct deterministic PW analysis.
The same native law and profile occur throughout. For a fixed case and
accuracy the compact set precedes the choice of viscosity and window.
-/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion Filter MeasureTheory
open scoped ENNReal Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

namespace MMSMPhysical.EmporerLink.PW
open MMSMPhysical.LocalNative.Deterministic.PW

variable (L : Laws)

/-- Exact window defect, before any quantum exclusion assumption. -/
theorem action_loss (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ) :
    Tendsto ((Compact.observations i).best (L i) ν n) atTop
      (𝓝 (law L i {a | (profile analysis.nativeFlows i ν).action ν n a = ∞})) :=
  Compact.action_loss analysis L i ν n

theorem shared_iff_cx :
    Compact.SharedTests L ↔ CX_quantum_exclusion Data (law L) (profile analysis.nativeFlows) :=
  Compact.shared_iff_cx analysis L

theorem shared_iff_mmsm :
    Compact.SharedTests L ↔ MMSM.MMSM Data (law L) analysis.selected :=
  Compact.shared_iff_mmsm analysis L

theorem exhausts_iff_cx :
    Exhausts L ↔ CX_quantum_exclusion Data (law L) (profile analysis.nativeFlows) :=
  exhaustion_iff_cx analysis L

/-- Each case has a fixed observation sequence. Each accuracy has a
single law-dependent compact set for every viscosity and horizon. -/
theorem screens (cx : CX_quantum_exclusion Data (law L) (profile analysis.nativeFlows)) :
    Compact.SharedTests L ∧ Exhausts L ∧ CompactVanishes Compact.observations L := by
  have hs := Compact.shared_of_cx analysis L cx
  exact ⟨hs, Compact.exhausts_of_shared L hs, (Compact.iff_cx analysis L).mpr cx⟩

/-- MMSM through finite screens with quantum exclusion kept explicit. -/
theorem main (cx : CX_quantum_exclusion Data (law L) (profile analysis.nativeFlows)) :
    MMSM.MMSM Data (law L) analysis.selected :=
  MMSMPhysical.of_emporer L analysis.nativeFlows analysis.nativeGraphs (screens L cx).2.1

#print axioms MMSMPhysical.EmporerLink.PW.main
#print axioms MMSMPhysical.EmporerLink.PW.screens
#print axioms MMSMPhysical.EmporerLink.PW.action_loss

end MMSMPhysical.EmporerLink.PW
end
