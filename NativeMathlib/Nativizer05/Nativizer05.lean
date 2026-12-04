import Mathlib.Order.SetNotation

/-!
N5-01: an isolated receiving module for the finite-window indexed-set layer.
These proofs use the vendored original Mathlib module identities. The live
MMSM caller is unchanged.
-/

namespace Nativizer05

universe u v
variable {D : Type u} {W : Type v}

/-- Finite certificate budgets exhaust the image of the trace map. -/
theorem finiteTraces_exhaust (trace : W → D) (cost : W → Nat) :
    (⋃ k : Nat, {a : D | ∃ x, trace x = a ∧ cost x ≤ k}) = Set.range trace := by
  apply Set.ext
  intro a
  constructor
  · intro ha
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    rcases hk with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact Set.mem_iUnion.mpr ⟨cost x, ⟨x, hx, Nat.le_refl _⟩⟩

/-- All indexed windows amount to pointwise membership in every window. -/
theorem allWindows_iff (S : Nat → Set D) (a : D) :
    a ∈ ⋂ n, S n ↔ ∀ n, a ∈ S n :=
  Set.mem_iInter

end Nativizer05
