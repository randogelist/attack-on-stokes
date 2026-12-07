/-
Finite-sum declaration slice adapted from Mathlib/Algebra/BigOperators/Fin.lean.
Copyright (c) 2020 Yury Kudryashov, Anne Baanen.
Released under Apache 2.0. Upstream: db584cd6d46c92f209a44c0f1c829460d327499d.
Only the additive endpoints needed by Stokes callers and their local support.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Basic
import BTierLeanTreeMirror.NativeImports.SmallIdentities.FiniteFoldCore

set_option autoImplicit false
open scoped BigOperators

namespace BTierLeanTreeMirror.NativeImports.SmallIdentities.FiniteSum

universe u
variable {M : Type u} [AddCommMonoid M] {n : Nat}

/-- Use the actual Finset enumeration rather than importing the Fin big-operator library. -/
theorem sum_univ_def (f : Fin n → M) :
    (∑ i, f i) = ((List.finRange n).map f).sum := by
  simp only [Finset.sum_eq_multiset_sum, Finset.val_univ_fin,
    Multiset.map_coe, Multiset.sum_coe]

theorem sum_ofFn (f : Fin n → M) :
    (List.ofFn f).sum = ∑ i, f i := by
  rw [List.ofFn_eq_map, sum_univ_def]

/-- Compare the native recursion with the canonical ordered list sum. -/
private theorem foldFin_eq_ofFn (n : Nat) (f : Fin n → M) :
    FiniteFoldCore.foldFin (0 : M) (fun x y => x + y) n f = (List.ofFn f).sum := by
  induction n with
  | zero => rw [FiniteFoldCore.foldFin_zero, List.ofFn_zero, List.sum_nil]
  | succ n ih =>
    rw [FiniteFoldCore.foldFin_succ, List.ofFn_succ, List.sum_cons]
    exact congrArg (fun x : M => f 0 + x) (ih (fun i => f i.succ))

/-- Exact compatibility with the native Fin recursion. -/
theorem sum_eq_native (f : Fin n → M) :
    (∑ i, f i) = FiniteFoldCore.foldFin (0 : M) (fun x y => x + y) n f :=
  (sum_ofFn f).symm.trans (foldFin_eq_ofFn n f).symm

theorem sum_univ_zero (f : Fin 0 → M) : (∑ i, f i) = 0 := by
  (sum_eq_native f).trans (FiniteFoldCore.foldFin_zero _ _ f)

theorem sum_univ_succ (f : Fin (n + 1) → M) :
    (∑ i, f i) = f 0 + ∑ i : Fin n, f i.succ := by
  calc
    (∑ i, f i) = FiniteFoldCore.foldFin (0 : M) (fun x y => x + y) (n + 1) f :=
      sum_eq_native f
    _ = f 0 + FiniteFoldCore.foldFin (0 : M) (fun x y => x + y) n (fun i => f i.succ) :=
      FiniteFoldCore.foldFin_succ _ _ _ _
    _ = f 0 + ∑ i : Fin n, f i.succ :=
      congrArg (fun x => f 0 + x) (sum_eq_native (fun i : Fin n => f i.succ)).symm

theorem sum_univ_one (f : Fin 1 → M) : (∑ i, f i) = f 0 := by
  calc
    (∑ i, f i) = f 0 + ∑ i : Fin 0, f i.succ := sum_univ_succ f
    _ = f 0 := by rw [sum_univ_zero, add_zero]

theorem sum_univ_two (f : Fin 2 → M) :
    (∑ i, f i) = f 0 + f 1 := by
  calc
    (∑ i, f i) = f 0 + ∑ i : Fin 1, f i.succ := sum_univ_succ f
    _ = f 0 + f 1 :=
      congrArg (fun x => f 0 + x) (sum_univ_one (fun i : Fin 1 => f i.succ))

theorem sum_univ_three (f : Fin 3 → M) :
    (∑ i, f i) = f 0 + f 1 + f 2 := by
  calc
    (∑ i, f i) = f 0 + ∑ i : Fin 2, f i.succ := sum_univ_succ f
    _ = f 0 + (f 1 + f 2) :=
      congrArg (fun x => f 0 + x) (sum_univ_two (fun i : Fin 2 => f i.succ))
    _ = f 0 + f 1 + f 2 := (add_assoc _ _ _).symm

end BTierLeanTreeMirror.NativeImports.SmallIdentities.FiniteSum
