import Mathlib.Order.SetNotation
import BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

/-! Finite witness sections and their exhaustion of the horizon trace image. -/

open Set
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v

/-- Finite-horizon witnesses with trace-preserving shortening. -/
structure Windows (D : Type u) where
  Witness : Nat → Type v
  trace : ∀ n, Witness n → D
  shorten : ∀ {m n}, m ≤ n → ∀ ⦃a : D⦄,
    (∃ x, trace n x = a) → ∃ x, trace m x = a

namespace Windows

variable {D : Type u} (W : Windows.{u,v} D)

def admitted (n : Nat) : Set D := NativeImports.Nativizer05.IndexedSetCore.range (W.trace n)
def allAdmitted : Set D := NativeImports.Nativizer05.IndexedSetCore.iInter W.admitted

/-- Membership of the all-window trace set through the native indexed-set core. -/
theorem mem_allAdmitted_iff (a : D) : a ∈ W.allAdmitted ↔ ∀ n, a ∈ W.admitted n := by
  change NativeImports.Nativizer05.IndexedSetCore.iInter (fun n => W.admitted n) a ↔
    ∀ n, W.admitted n a
  exact NativeImports.Nativizer05.IndexedSetCore.mem_iInter

end Windows

variable {D : Type u} (W : Windows.{u,v} D)

abbrev Cost := ∀ m, W.Witness m → Nat

/-- Traces represented by a witness of finite certificate cost at most `k`. -/
def finiteTraces (c : Cost W) (m k : Nat) : Set D :=
  {a | ∃ x, W.trace m x = a ∧ c m x ≤ k}

/-- Finite certificate budgets exhaust the horizon trace image. -/
theorem finiteTraces_exhaust (c : Cost W) (m : Nat) :
    (⋃ k, finiteTraces W c m k) = W.admitted m := by
  change NativeImports.Nativizer05.IndexedSetCore.iUnion
    (fun k : Nat => fun a : D => ∃ x : W.Witness m, W.trace m x = a ∧ c m x ≤ k) =
      NativeImports.Nativizer05.IndexedSetCore.range (W.trace m)
  exact NativeImports.Nativizer05.IndexedSetCore.finiteTraces_exhaust (W.trace m) (c m)

end BTierLeanTreeMirror.MMSM
