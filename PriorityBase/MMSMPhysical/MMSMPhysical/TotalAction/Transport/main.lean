import MMSMPhysical.TotalAction.Transport.Spine.Native

/-! MMSM TotalAction BX36–41. Deterministic realizations are explicit
inputs. CX01 is the original fixed-law quantum exclusion statement. -/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05
open Native CXCore

variable {H : MMSM.Case → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℝ (H i)]

/-- (95) and the two-dimensional branch before using the law. -/
theorem deterministic (p : Inputs H) :
    (∀ i : MMSM.Case, 3 ≤ i.1.val → ∀ ν, RawBands i ν) ∧
    (∀ i : MMSM.Case, i.1.val = 2 → ∀ ν, RawTwo i ν) :=
  ⟨p.bands, p.family.dimTwo⟩

/-- (97), expressed as two adjacent equivalences. -/
theorem main (p : Inputs H) :
    (CX01 ↔ ∀ i ν, selectedLaw i (finiteSet i ν) = 1) ∧
    ((∀ i ν, selectedLaw i (finiteSet i ν) = 1) ↔
      ∀ i ν, selectedLaw i {a | J i ν a = ⊤} = 0) :=
  ⟨p.family.quantum_iff, p.family.quantum_iff.symm.trans p.family.null_iff⟩

/-- A separate conclusion for each fixed case and viscosity. -/
theorem under_quantum_exclusion (p : Inputs H) (cx : CX01) :
    ∀ i : MMSM.Case, ∀ ν : MMSM.RealViscosity,
      selectedLaw i (finiteSet i ν) = 1 ∧ selectedLaw i {a | J i ν a = ⊤} = 0 :=
  fun i ν => ⟨p.family.quantum_iff.mp cx i ν, p.family.null_iff.mp cx i ν⟩

end MMSMPhysical.TotalAction.Realize.R05
end
