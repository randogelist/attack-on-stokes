import MMSMPhysical.LocalNative.Deterministic.Spine.Assembly

/-!
MMSMPhysical D01–D05 • PreLean r1

The two parameter-free targets are products and linear. The other
statements expose all residual deterministic parameters. No assertion
of nonemptiness of these parameters is made here.
-/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore

theorem products : ProductBounds := native_productBounds

def linear {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
    (M : Chart d Ω) (ν : MMSM.RealViscosity) : LinearEstimates M ν := linearEstimates M ν

theorem start (R : PhysicalTests) (W : WholeFacts) (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i) :
    ∃ H : ℝ, 0 < H ∧ ∃ u p, Solves i ν a u p H :=
  LocalNative.start products (estimates R W) i ν a

theorem inputs_nonempty (R : PhysicalTests) (W : WholeFacts) : Nonempty Inputs :=
  ⟨inputs R W⟩

def localAnalysis (R : PhysicalTests) (W : WholeFacts) : CXCore.LocalAnalysis :=
  LocalNative.localAnalysis (inputs R W)

theorem equivalence (R : PhysicalTests) (W : WholeFacts) (L : Laws) :
    MMSM.MMSM Data (law L) (localAnalysis R W).selected ↔
      CX_quantum_exclusion Data (law L) (profile (localAnalysis R W).nativeFlows) :=
  LocalNative.equivalence (inputs R W) L

theorem main (R : PhysicalTests) (W : WholeFacts) (L : Laws)
    (cx : CX_quantum_exclusion Data (law L) (profile (localAnalysis R W).nativeFlows)) :
    MMSM.MMSM Data (law L) (localAnalysis R W).selected :=
  LocalNative.main (inputs R W) L cx

end MMSMPhysical.LocalNative.Deterministic
end
