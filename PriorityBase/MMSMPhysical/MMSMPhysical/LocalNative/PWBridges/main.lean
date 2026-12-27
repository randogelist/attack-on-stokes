import MMSMPhysical.LocalNative.PWBridges.Spine.Assembly

/-!
PhysicalTests and WholeFacts, r12 bridge candidate.
The two TimeTests are independent of AnalyticData.
The joint endpoint and the downstream results retain that parameter.
-/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.PWBridges
open CXCore Deterministic

theorem native_time {d : ℕ} (hd : 2 ≤ d) (ν : MMSM.RealViscosity) :
    TimeTests (TP d hd) ν ∧ TimeTests (WP d hd) ν :=
  ⟨timeTests (TP d hd) ν hd (Translation.periodic_wave d),
   timeTests (WP d hd) ν hd (Translation.whole_wave d)⟩

theorem main (a : AnalyticData) : Nonempty PhysicalTests ∧ WholeFacts :=
  ⟨⟨a.physical⟩, a.whole⟩

theorem inputs_nonempty (a : AnalyticData) : Nonempty Inputs :=
  Deterministic.inputs_nonempty a.physical a.whole

theorem start (a : AnalyticData) (i : MMSM.Case) (ν : MMSM.RealViscosity) (b : Data i) :
    ∃ H : ℝ, 0 < H ∧ ∃ u p, Solves i ν b u p H :=
  Deterministic.start a.physical a.whole i ν b

theorem equivalence (a : AnalyticData) (L : Laws) :
    MMSM.MMSM Data (law L) (Deterministic.localAnalysis a.physical a.whole).selected ↔
      CX_quantum_exclusion Data (law L)
        (profile (Deterministic.localAnalysis a.physical a.whole).nativeFlows) :=
  Deterministic.equivalence a.physical a.whole L

end MMSMPhysical.LocalNative.PWBridges
end
