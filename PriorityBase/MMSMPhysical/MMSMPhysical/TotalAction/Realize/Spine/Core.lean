import MMSMPhysical.TotalAction.Realize.Spine.Physical

/-!
MMSM total action, BX30–34. The deterministic inputs are explicit.
The probability statements use the fixed registered law at each viscosity.
-/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize
open Native CXCore

/-- Direct construction from common velocity lifts and the finite-strip
spatial estimates. The Hilbert spaces may vary with the registered case. -/
theorem of_frames {H V : MMSM.Case → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, NormedAddCommGroup (V i)]
    (p : ∀ i : MMSM.Case, 5 ≤ i.1.val → ∀ (ν : MMSM.RealViscosity) (a : Data i),
      duration i ν a = ⊤ →
      ∃ x : RayLift (H i) (V i) ν.val (kinetic i ν a) (chargeAt i ν a), Frames x i.1.val) :
    ∀ i : MMSM.Case, 5 ≤ i.1.val → ∀ ν, Realization i ν :=
  fun i hd ν => from_strips i ν hd (raw_of_frames i ν (p i hd ν))

structure Family : Prop where
  dimTwo : ∀ i : MMSM.Case, i.1.val = 2 → ∀ ν, RawTwo i ν
  higher : ∀ i : MMSM.Case, 3 ≤ i.1.val → ∀ ν, RawBands i ν

theorem Family.assemble (p : Family) : AllDimensions := by
  refine ⟨?_,?_,?_⟩
  · exact fun i hd ν => two i ν (p.dimTwo i hd ν)
  · exact fun i hd _ ν => shells i ν hd (p.higher i hd ν)
  · exact fun i hd ν => from_strips i ν hd (p.higher i (by omega) ν)

theorem Family.deterministic (p : Family) (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    escaping i ν = ∅ ∧ (∀ a, J i ν a < ⊤ ↔ duration i ν a = ⊤) ∧
      finiteSet i ν = (pw.selected i ν).admitted ∧ MeasurableSet (finiteSet i ν) := by
  have h := p.assemble.tight i ν
  exact ⟨no_escape i ν h, pathwise i ν h, finite_eq_trace i ν h, finite_measurable i ν h⟩

theorem Family.failure_event (p : Family) (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    {a | J i ν a = ⊤} = {a | duration i ν a < ⊤} := by
  rw [bad_split, (p.deterministic i ν).1, Set.union_empty]
  ext a
  exact lt_top_iff_ne_top.symm

theorem Family.failure_mass (p : Family) (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    selectedLaw i {a | J i ν a = ⊤} = selectedLaw i {a | duration i ν a < ⊤} :=
  congrArg (selectedLaw i) (p.failure_event i ν)

theorem Family.quantum_iff (p : Family) :
    CX01 ↔ ∀ i ν, selectedLaw i (finiteSet i ν) = 1 :=
  equivalence p.assemble

theorem Family.null_iff (p : Family) :
    CX01 ↔ ∀ i ν, selectedLaw i {a | J i ν a = ⊤} = 0 :=
  forall_congr' fun i => forall_congr' fun ν => cell_iff_null i ν (p.assemble.tight i ν)

end MMSMPhysical.TotalAction.Realize
end
