import MMSMPhysical.LocalNative.Deterministic.PW.Spine.PhysicalTests
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.WholeFacts

/-!
PhysicalTests and WholeFacts for the native deterministic chart.
The two constructors have no external hypotheses. The final equivalence
retains the original law parameter and the selected native flows.
-/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore

theorem main : Nonempty PhysicalTests ∧ WholeFacts :=
  ⟨⟨physicalTests⟩,wholeFacts⟩

def nativeEstimates : ∀ i ν, Cases native_productBounds.products i ν :=
  Deterministic.estimates physicalTests wholeFacts

def nativeInputs : Inputs := Deterministic.inputs physicalTests wholeFacts

def analysis : CXCore.LocalAnalysis :=
  Deterministic.localAnalysis physicalTests wholeFacts

theorem start (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i) :
    ∃ H : ℝ, 0 < H ∧ ∃ u p, Solves i ν a u p H :=
  Deterministic.start physicalTests wholeFacts i ν a

theorem equivalence (L : Laws) :
    MMSM.MMSM Data (law L) analysis.selected ↔
      CX_quantum_exclusion Data (law L) (profile analysis.nativeFlows) :=
  Deterministic.equivalence physicalTests wholeFacts L

end MMSMPhysical.LocalNative.Deterministic.PW
end
