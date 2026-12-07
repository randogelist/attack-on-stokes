import BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

/-!
# Native null predicate ideal and equality modulo null sets

The input laws are precisely the null-set consequences of an outer
measure: the empty predicate is null, nullity is hereditary under
containment, and countable unions of null predicates are null.
These laws are fields of an interface, not new global axioms.
OuterNullCore supplies them from an actual canonical outer measure.
All derived logic here depends only on Init and IndexedSetCore.
Prepared source; no native compiler receipt.
-/
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer05.NullPredicateCore

open BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

universe u v
variable {D : Type u}

/-- The null predicates form a hereditary sigma-ideal. -/
structure NullIdeal (D : Type u) where
  isNull : Pred D → Prop
  empty_mem : isNull (fun _ => False)
  downward : ∀ {s t : Pred D}, subset s t → isNull t → isNull s
  union_nat : ∀ f : Nat → Pred D, (∀ n, isNull (f n)) → isNull (iUnion f)

namespace NullIdeal

variable (K : NullIdeal D)

theorem union_mem {s t : Pred D} (hs : K.isNull s) (ht : K.isNull t) :
    K.isNull (union s t) := by
  let f : Nat → Pred D := fun n => Nat.casesOn n s (fun _ => t)
  have hf : ∀ n, K.isNull (f n) := by
    intro n
    cases n with
    | zero => exact hs
    | succ n => exact ht
  refine K.downward (t := iUnion f) ?_ (K.union_nat f hf)
  intro x hx
  cases hx with
  | inl hx => exact mem_iUnion.mpr ⟨0, hx⟩
  | inr hx => exact mem_iUnion.mpr ⟨1, hx⟩

/-- Inclusion modulo a null error. -/
def AELE (s t : Pred D) : Prop := K.isNull (diff s t)

/-- Equality modulo null errors in both directions. -/
def AEEq (s t : Pred D) : Prop := K.AELE s t ∧ K.AELE t s

theorem aeLE_of_subset {s t : Pred D} (h : subset s t) : K.AELE s t :=
  K.downward (t := fun _ => False) (fun {_} hx => hx.2 (h hx.1)) K.empty_mem

theorem aeLE_refl (s : Pred D) : K.AELE s s :=
  K.aeLE_of_subset (fun {_} h => h)

theorem aeLE_trans {s t r : Pred D} (hst : K.AELE s t) (htr : K.AELE t r) :
    K.AELE s r := by
  refine K.downward (t := union (diff s t) (diff t r)) ?_ (K.union_mem hst htr)
  intro x hx
  classical
  by_cases ht : t x
  · exact Or.inr ⟨ht, hx.2⟩
  · exact Or.inl ⟨hx.1, ht⟩

theorem aeEq_refl (s : Pred D) : K.AEEq s s :=
  ⟨K.aeLE_refl s, K.aeLE_refl s⟩

theorem aeEq_symm {s t : Pred D} (h : K.AEEq s t) : K.AEEq t s :=
  ⟨h.2, h.1⟩

theorem aeEq_trans {s t r : Pred D} (hst : K.AEEq s t) (htr : K.AEEq t r) :
    K.AEEq s r :=
  ⟨K.aeLE_trans hst.1 htr.1, K.aeLE_trans htr.2 hst.2⟩

/-- The symmetric difference is null exactly for equal predicates modulo nullity. -/
theorem aeEq_iff_symmDiff {s t : Pred D} :
    K.AEEq s t ↔ K.isNull (union (diff s t) (diff t s)) :=
  ⟨fun h => K.union_mem h.1 h.2,
    fun h => ⟨K.downward (fun {_} hx => Or.inl hx) h,
      K.downward (fun {_} hx => Or.inr hx) h⟩⟩

theorem aeEq_compl {s t : Pred D} (h : K.AEEq s t) :
    K.AEEq (compl s) (compl t) := by
  constructor
  · exact K.downward (t := diff t s)
      (fun {_} hx => ⟨Classical.byContradiction hx.2, hx.1⟩) h.2
  · exact K.downward (t := diff s t)
      (fun {_} hx => ⟨Classical.byContradiction hx.2, hx.1⟩) h.1

/-- Removing a predicate changes a set only by a null error exactly when
their intersection is null. No measurability is required for this identity. -/
theorem aeEq_remove_iff {s t : Pred D} :
    K.AEEq (diff s t) s ↔ K.isNull (fun x => s x ∧ t x) := by
  constructor
  · intro h
    exact K.downward (t := diff s (diff s t))
      (fun {_} hx => ⟨hx.1, fun hst => hst.2 hx.2⟩) h.2
  · intro h
    refine ⟨K.aeLE_of_subset (fun {_} hx => hx.1), ?_⟩
    exact K.downward (t := fun x => s x ∧ t x)
      (fun {_} hx => ⟨hx.1, Classical.byContradiction (fun hnt => hx.2 ⟨hx.1, hnt⟩)⟩) h

end NullIdeal

/-- The error of an indexed union is contained in the union of errors.
This inclusion itself holds for arbitrary index sorts. -/
theorem iUnion_diff_subset {I : Sort v} (f g : I → Pred D) :
    subset (diff (iUnion f) (iUnion g)) (iUnion (fun i => diff (f i) (g i))) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
  exact mem_iUnion.mpr ⟨i, ⟨hi, fun hgi => hx.2 (mem_iUnion.mpr ⟨i, hgi⟩)⟩⟩

namespace NullIdeal

variable (K : NullIdeal D)

theorem aeEq_iUnion_nat (f g : Nat → Pred D) (h : ∀ n, K.AEEq (f n) (g n)) :
    K.AEEq (iUnion f) (iUnion g) :=
  ⟨K.downward (iUnion_diff_subset f g) (K.union_nat _ (fun n => (h n).1)),
    K.downward (iUnion_diff_subset g f) (K.union_nat _ (fun n => (h n).2))⟩

end NullIdeal

end BTierLeanTreeMirror.NativeImports.Nativizer05.NullPredicateCore
