import MMSMPhysical.EmporerLink.Spine.CompactLoss
import MMSMPhysical.EmporerLink.Spine.Probes

/-! A fixed countable list of Emporer observations per native case.
This endpoint has no hypothesis about frames or mixed inversion. -/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion Filter MeasureTheory
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MMSMPhysical.EmporerLink.Compact

def observations : ProbeFamily :=
  fun i => Classical.choose (Probes.thin (emporerProbe i) (emporer_separates i))

theorem observations_origin (i : MMSM.Case) (k : ℕ) :
    (observations i).row k = 0 ∨
    ∃ (j : ProbeIndex i) (r : ℝ), (observations i).row k = r • emporerProbe i j :=
  Classical.choose_spec (Probes.thin (emporerProbe i) (emporer_separates i)) k

variable (A : CXCore.LocalAnalysis) (L : Laws)

theorem action_loss (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ) :
    Tendsto ((observations i).best (L i) ν n) atTop
      (𝓝 (law L i {a | (profile A.nativeFlows i ν).action ν n a = ∞})) := by
  have hc : (profile A.nativeFlows i ν).Calibrated ν :=
    CXCore.restart_calibrated (A.nativeFlows i ν) (A.solvers i ν).restart
  rw [(profile A.nativeFlows i ν).infinite_eq hc n]
  exact (observations i).exact_loss (L i) (A.nativeGraphs i ν) n

theorem iff_cx : CompactVanishes observations L ↔
    CX_quantum_exclusion Data (law L) (profile A.nativeFlows) :=
  compact_iff_cx observations A L

theorem iff_mmsm : CompactVanishes observations L ↔ MMSM.MMSM Data (law L) A.selected :=
  compact_iff_mmsm observations L A.nativeFlows A.nativeGraphs

theorem main (cx : CX_quantum_exclusion Data (law L) (profile A.nativeFlows)) :
    MMSM.MMSM Data (law L) A.selected ∧ Exhausts L ∧ CompactVanishes observations L :=
  compact_frontier observations A L cx

end MMSMPhysical.EmporerLink.Compact
end
