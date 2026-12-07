import BTierLeanTreeMirror.NativeImports.SmallIdentities.FiniteSum
import BTierLeanTreeMirror.NativeImports.SmallIdentities.PredicateLeaf
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.SetNotation

/-!
Comparison-only target. Broad upstream imports are permitted here only.
Never import this module from the production declaration slices.
Each proof equality checks that the original and candidate prove the same
proposition (proof irrelevance); it is not a new mathematical assumption.
-/

set_option autoImplicit false
open scoped BigOperators

namespace BTierLeanTreeMirror.NativeImports.SmallIdentities.LeafCompatibility

universe u v w
variable {M : Type u} [AddCommMonoid M] {n : Nat}

theorem sum_univ_def_same (f : Fin n → M) :
    FiniteSum.sum_univ_def f = Fin.sum_univ_def f := Subsingleton.elim _ _

theorem sum_ofFn_same (f : Fin n → M) :
    FiniteSum.sum_ofFn f = Fin.sum_ofFn f := Subsingleton.elim _ _

theorem sum_univ_zero_same (f : Fin 0 → M) :
    FiniteSum.sum_univ_zero f = Fin.sum_univ_zero f := Subsingleton.elim _ _

theorem sum_univ_succ_same (f : Fin (n + 1) → M) :
    FiniteSum.sum_univ_succ f = Fin.sum_univ_succ f := Subsingleton.elim _ _

theorem sum_univ_one_same (f : Fin 1 → M) :
    FiniteSum.sum_univ_one f = Fin.sum_univ_one f := Subsingleton.elim _ _

theorem sum_univ_two_same (f : Fin 2 → M) :
    FiniteSum.sum_univ_two f = Fin.sum_univ_two f := Subsingleton.elim _ _

theorem sum_univ_three_same (f : Fin 3 → M) :
    FiniteSum.sum_univ_three f = Fin.sum_univ_three f := Subsingleton.elim _ _

variable {D : Type u} {X : Sort v} {I : Sort w}

theorem set_ext_same {A B : Set D} (h : ∀ a : D, a ∈ A ↔ a ∈ B) :
    PredicateLeaf.ext (A := A) (B := B) h = Set.ext h := Subsingleton.elim _ _

theorem mem_range_same (f : X → D) (a : D) :
    PredicateLeaf.mem_range f a = (Set.mem_range : a ∈ Set.range f ↔ ∃ x, f x = a) :=
  Subsingleton.elim _ _

theorem range_iInter_receiver (f : X → D) (A : I → Set D)
    (h : ∀ a : D, (∃ x, f x = a) ↔ ∀ i, a ∈ A i) :
    Set.range f = Set.iInter A :=
  PredicateLeaf.range_eq_iInter_of_iff f A h

end BTierLeanTreeMirror.NativeImports.SmallIdentities.LeafCompatibility
