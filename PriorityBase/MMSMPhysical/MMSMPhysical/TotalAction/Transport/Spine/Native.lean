import MMSMPhysical.TotalAction.Transport.Spine.Tail
import MMSMPhysical.TotalAction.Transport.Spine.Sources

/-! BX39–41. The velocity selection, the two real observables, duration,
action, and the law below all come from the reference project. -/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open Set
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05
open Native CXCore

variable (i : MMSM.Case) (ν : MMSM.RealViscosity)

/-- (96) alone suffices for the strip part of RawBands, given the trace.
Quantification over positive eligible times is essential here. -/
theorem raw_of_cap
    (p : ∀ a : Data i, duration i ν a = ⊤ →
      (∃ A, OnRay ν.val (kinetic i ν a) A (chargeAt i ν a)) ∧
        ∀ T : ℝ, 0 < T → Eligible i.1.val ν.val (kinetic i ν a 0) T →
          chargeAt i ν a T ≤ (2 * radius i.1.val ν.val T) ^ (i.1.val-1) * kinetic i ν a 0) :
    RawBands i ν := by
  intro a ha
  obtain ⟨⟨A,w⟩,h⟩ := p a ha
  exact ⟨⟨A,w⟩,strips_of_cap w.energy_nonneg (fun t ht hel =>
    ⟨ENNReal.toReal_nonneg, h t ht hel⟩)⟩

section Cell
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem raw_of_windows
    (p : ∀ a : Data i, duration i ν a = ⊤ →
      ∃ A, Windows V i.1.val ν.val (kinetic i ν a) A (chargeAt i ν a)) :
    RawBands i ν := by
  intro a ha
  obtain ⟨A,w⟩ := p a ha
  exact ⟨⟨A,w.trace⟩,w.strips ν.property⟩

theorem raw_of_comparison (hd : 3 ≤ i.1.val)
    (p : ∀ a : Data i, duration i ν a = ⊤ →
      ∃ A, StrongWindows V i.1.val ν.val (kinetic i ν a) A (chargeAt i ν a)) :
    RawBands i ν := by
  apply raw_of_cap i ν
  intro a ha
  obtain ⟨A,w⟩ := p a ha
  exact ⟨⟨A,w.forget.trace⟩,fun _ ht hel => (w.cap hd ν.property ht hel).2⟩

theorem raw_two_of_windows
    (p : ∀ a : Data i, duration i ν a = ⊤ →
      ∃ A, TwoWindows V ν.val (kinetic i ν a) A (chargeAt i ν a)) :
    RawTwo i ν := by
  intro a ha
  obtain ⟨A,w⟩ := p a ha
  exact ⟨A,w.result⟩

/-- (94). The window here is the original cost, truncated at the actual
lifetime. No event of simultaneous full measure is used. -/
theorem native_tail (hd : 3 ≤ i.1.val) (a : Data i) (ha : duration i ν a = ⊤)
    {A : ℝ → ℝ} (p : StrongWindows V i.1.val ν.val (kinetic i ν a) A (chargeAt i ν a))
    {T : ℝ} (ht : 0 < T) (hel : Eligible i.1.val ν.val (kinetic i ν a 0) T) :
    J i ν a < ⊤ ∧ (J i ν a).toReal -
      (cost ν.val (duration i ν a) (Q i ν a) T).toReal ∈ Icc 0
        ((scale i.1.val ν.val ^ (i.1.val-1) * (improved i.1.val * initialEnergy i a) ^ 2) /
          (((i.1.val - 2 : ℕ) : ℝ) * ν.val ^ 3 * T ^ (i.1.val-2))) := by
  rw [global_J i ν a ha, ha, ← kinetic_zero i ν a]
  exact p.tail hd ν.property (q_read i ν a ha) ht hel

end Cell

/-- Remaining domain construction. Neither Strips nor OnRay, RawBands,
Family, action finiteness or any probability statement is a field.
The bottom-ball data used in (94) are unnecessary for (95) and (97). -/
structure Inputs (H : MMSM.Case → Type*) [∀ c, NormedAddCommGroup (H c)]
    [∀ c, InnerProductSpace ℝ (H c)] : Prop where
  two : ∀ c : MMSM.Case, c.1.val = 2 →
    ∀ (v : MMSM.RealViscosity) (a : Data c), duration c v a = ⊤ →
      ∃ A, TwoWindows (H c) v.val (kinetic c v a) A (chargeAt c v a)
  higher : ∀ c : MMSM.Case, 3 ≤ c.1.val →
    ∀ (v : MMSM.RealViscosity) (a : Data c), duration c v a = ⊤ →
      ∃ A, Windows (H c) c.1.val v.val (kinetic c v a) A (chargeAt c v a)

variable {H : MMSM.Case → Type*} [∀ c, NormedAddCommGroup (H c)]
  [∀ c, InnerProductSpace ℝ (H c)]

theorem Inputs.bands (p : Inputs H) :
    ∀ c : MMSM.Case, 3 ≤ c.1.val → ∀ v, RawBands c v :=
  fun c hd v => raw_of_windows c v (p.higher c hd v)

theorem Inputs.family (p : Inputs H) : Family :=
  ⟨fun c hd v => raw_two_of_windows c v (p.two c hd v), p.bands⟩

theorem Inputs.events (p : Inputs H) :
    escaping i ν = ∅ ∧ (∀ a, J i ν a < ⊤ ↔ duration i ν a = ⊤) ∧
    finiteSet i ν = (pw.selected i ν).admitted ∧ MeasurableSet (finiteSet i ν) ∧
    {a | J i ν a = ⊤} = {a | duration i ν a < ⊤} ∧
    selectedLaw i {a | J i ν a = ⊤} = selectedLaw i {a | duration i ν a < ⊤} := by
  obtain ⟨he,hj,hs,hm⟩ := p.family.deterministic i ν
  exact ⟨he,hj,hs,hm,p.family.failure_event i ν,p.family.failure_mass i ν⟩

end MMSMPhysical.TotalAction.Realize.R05
end
