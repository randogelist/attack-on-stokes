import BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

/-!
# Mathlib-free finite trace core

Predicate-valued finite witness sections, exact trace shortening and certificate
exhaustion. The receiving MMSM.FiniteTrace module preserves the original
Mathlib Set-facing signatures. Only Init and the existing Init-only predicate
core are required here. Prepared source, not a native work-pass receipt.
-/
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

open BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

universe u v

/-- Finite-horizon witnesses with trace-preserving shortening. -/
structure Windows (D : Type u) where
  Witness : Nat → Type v
  trace : ∀ n, Witness n → D
  shorten : ∀ {m n}, m ≤ n → ∀ ⦃a : D⦄,
    (∃ x, trace n x = a) → ∃ x, trace m x = a

namespace Windows

variable {D : Type u} (W : Windows.{u,v} D)

def admittedPred (n : Nat) : Pred D := range (W.trace n)
def allAdmittedPred : Pred D := iInter W.admittedPred

theorem mem_allAdmittedPred_iff (a : D) :
    W.allAdmittedPred a ↔ ∀ n, W.admittedPred n a :=
  mem_iInter

/-- Shortening implies containment of the corresponding trace images. -/
theorem admittedPred_antitone {m n : Nat} (hmn : m ≤ n) :
    subset (W.admittedPred n) (W.admittedPred m) :=
  range_subset_of_lift (W.trace n) (W.trace m) (W.shorten hmn)

end Windows

variable {D : Type u} (W : Windows.{u,v} D)

abbrev Cost := ∀ m, W.Witness m → Nat

def finiteTracePred (c : Cost W) (m k : Nat) : Pred D :=
  fun a => ∃ x, W.trace m x = a ∧ c m x ≤ k

/-- Increasing the finite certificate budget preserves admission. -/
theorem finiteTracePred_monotone (c : Cost W) (m : Nat) {k l : Nat} (hkl : k ≤ l) :
    subset (finiteTracePred W c m k) (finiteTracePred W c m l) :=
  fun {_} ⟨x, hx, hk⟩ => ⟨x, hx, Nat.le_trans hk hkl⟩

theorem finiteTracePred_subset (c : Cost W) (m k : Nat) :
    subset (finiteTracePred W c m k) (W.admittedPred m) :=
  fun {_} ⟨x, hx, _⟩ => ⟨x, hx⟩

theorem finiteTracePred_exhaust (c : Cost W) (m : Nat) :
    iUnion (fun k => finiteTracePred W c m k) = W.admittedPred m :=
  NativeImports.Nativizer05.IndexedSetCore.finiteTraces_exhaust (W.trace m) (c m)

end BTierLeanTreeMirror.MMSM
