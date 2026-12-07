import Mathlib.Order.SetNotation
import BTierLeanTreeMirror.NativeImports.Nativizer05.FiniteTraceCore

/-! Finite witness sections and their exhaustion of the horizon trace image. -/

open Set
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v

namespace Windows

variable {D : Type u} (W : Windows.{u,v} D)

def admitted (n : Nat) : Set D := W.admittedPred n
def allAdmitted : Set D := W.allAdmittedPred

/-- Membership of the all-window trace set through the native indexed-set core. -/
theorem mem_allAdmitted_iff (a : D) : a ∈ W.allAdmitted ↔ ∀ n, a ∈ W.admitted n := by
  exact W.mem_allAdmittedPred_iff a

end Windows

variable {D : Type u} (W : Windows.{u,v} D)

/-- Traces represented by a witness of finite certificate cost at most `k`. -/
def finiteTraces (c : Cost W) (m k : Nat) : Set D :=
  finiteTracePred W c m k

/-- Finite certificate budgets exhaust the horizon trace image. -/
theorem finiteTraces_exhaust (c : Cost W) (m : Nat) :
    (⋃ k, finiteTraces W c m k) = W.admitted m := by
  change NativeImports.Nativizer05.IndexedSetCore.iUnion
    (fun k : Nat => finiteTracePred W c m k) = W.admittedPred m
  exact finiteTracePred_exhaust W c m

end BTierLeanTreeMirror.MMSM
