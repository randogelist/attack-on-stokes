import Mathlib.Data.Set.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.Monotone.Defs

/-!
# Nativizer 04: MMSM finite certificate exhaustion

The definitions and proof below are copied from
`B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Window.lean`
at project source ecc2d9409efcdfa1883197f1e5c3114f87b63eb6.
The measure-dependent `Windows.Realizes` and subsequent mass proofs are
outside this isolated set-theoretic cutout. The endpoint name and proof are unchanged.
Do not import this isolated target alongside the full live MMSM package.
-/

open Set
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v w

/-- Finite-horizon witnesses with trace-preserving shortening. -/
structure Windows (D : Type u) where
  Witness : Nat → Type v
  trace : ∀ n, Witness n → D
  shorten : ∀ {m n}, m ≤ n → ∀ ⦃a : D⦄,
    (∃ x, trace n x = a) → ∃ x, trace m x = a

namespace Windows

variable {D : Type u} (W : Windows.{u,v} D)

def admitted (n : Nat) : Set D := Set.range (W.trace n)
def allAdmitted : Set D := ⋂ n, W.admitted n

theorem admitted_antitone : Antitone W.admitted :=
  fun _ _ hmn _ ha => W.shorten hmn ha

end Windows

variable {D : Type u} (W : Windows.{u,v} D)

abbrev Cost := ∀ m, W.Witness m → Nat

/-- Traces represented by a witness of finite certificate cost at most `k`. -/
def finiteTraces (c : Cost W) (m k : Nat) : Set D :=
  {a | ∃ x, W.trace m x = a ∧ c m x ≤ k}

/-- Finite certificate budgets exhaust the horizon trace image. -/
theorem finiteTraces_exhaust (c : Cost W) (m : Nat) :
    (⋃ k, finiteTraces W c m k) = W.admitted m := by
  ext a
  constructor
  · intro ha
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
    rcases hk with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact Set.mem_iUnion.mpr ⟨c m x, ⟨x, hx, Nat.le_refl _⟩⟩

end BTierLeanTreeMirror.MMSM
