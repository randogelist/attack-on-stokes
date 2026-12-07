import BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

/-!
# Predicate sigma-algebra core

The three fields are precisely the ordinary sigma-algebra laws, not new
axioms of the project. All derived closure laws are proved using Init.
The canonical MeasurableSpace receiver supplies these fields unchanged.
No numerical measure or countable-additivity premise is introduced here.
Prepared source; no native work-pass receipt.
-/
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer04.SigmaPredicateCore

open BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

universe u v
variable {D : Type u}

/-- The exact predicate-valued sigma-algebra interface. -/
structure SigmaPred (D : Type u) where
  accepts : Pred D → Prop
  empty_mem : accepts (fun _ => False)
  compl_mem : ∀ s, accepts s → accepts (compl s)
  union_mem : ∀ f : Nat → Pred D, (∀ n, accepts (f n)) → accepts (iUnion f)

namespace SigmaPred

variable (S : SigmaPred D)

theorem of_compl {s : Pred D} (hs : S.accepts (compl s)) : S.accepts s := by
  have heq : compl (compl s) = s := by
    funext x
    apply propext
    exact ⟨fun h => Classical.byContradiction h, fun h hn => hn h⟩
  rw [← heq]
  exact S.compl_mem _ hs

theorem univ_mem : S.accepts (univ D) := by
  have heq : compl (fun _ : D => False) = univ D := by
    funext x
    apply propext
    exact ⟨fun _ => True.intro, fun _ h => h⟩
  rw [← heq]
  exact S.compl_mem _ S.empty_mem

/-- Countable closure from any surjective enumeration of the index sort. -/
theorem iUnion_enum {I : Sort v} (f : I → Pred D) (e : Nat → I)
    (he : ∀ i, ∃ n, e n = i) (hf : ∀ i, S.accepts (f i)) :
    S.accepts (iUnion f) := by
  have heq : iUnion (fun n => f (e n)) = iUnion f := by
    funext x
    apply propext
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e n, hn⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨n, hn⟩ := he i
      apply mem_iUnion.mpr
      refine ⟨n, ?_⟩
      rw [hn]
      exact hi
  rw [← heq]
  exact S.union_mem _ (fun n => hf (e n))

theorem iInter_nat (f : Nat → Pred D) (hf : ∀ n, S.accepts (f n)) :
    S.accepts (iInter f) := by
  have heq : compl (iUnion (fun n => compl (f n))) = iInter f := by
    funext x
    apply propext
    constructor
    · intro hx
      apply mem_iInter.mpr
      intro n
      apply Classical.byContradiction
      intro hn
      exact hx (mem_iUnion.mpr ⟨n, hn⟩)
    · intro hx hu
      obtain ⟨n, hn⟩ := mem_iUnion.mp hu
      exact hn (mem_iInter.mp hx n)
  rw [← heq]
  exact S.compl_mem _ (S.union_mem _ (fun n => S.compl_mem _ (hf n)))

/-- Binary union is a special case of the natural-indexed union law. -/
theorem union_mem₂ {s t : Pred D} (hs : S.accepts s) (ht : S.accepts t) :
    S.accepts (union s t) := by
  let f : Nat → Pred D := fun n => Nat.casesOn n s (fun _ => t)
  have heq : iUnion f = union s t := by
    funext x
    apply propext
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      cases n with
      | zero => exact Or.inl hn
      | succ n => exact Or.inr hn
    · intro hx
      cases hx with
      | inl hx => exact mem_iUnion.mpr ⟨0, hx⟩
      | inr hx => exact mem_iUnion.mpr ⟨1, hx⟩
  rw [← heq]
  apply S.union_mem
  intro n
  cases n with
  | zero => exact hs
  | succ n => exact ht

theorem inter_mem {s t : Pred D} (hs : S.accepts s) (ht : S.accepts t) :
    S.accepts (fun x => s x ∧ t x) := by
  have heq : compl (union (compl s) (compl t)) = (fun x => s x ∧ t x) := by
    funext x
    apply propext
    constructor
    · intro h
      exact ⟨Classical.byContradiction (fun hs' => h (Or.inl hs')),
        Classical.byContradiction (fun ht' => h (Or.inr ht'))⟩
    · intro h hn
      cases hn with
      | inl hn => exact hn h.1
      | inr hn => exact hn h.2
  rw [← heq]
  exact S.compl_mem _ (S.union_mem₂ (S.compl_mem _ hs) (S.compl_mem _ ht))

theorem diff_mem {s t : Pred D} (hs : S.accepts s) (ht : S.accepts t) :
    S.accepts (diff s t) :=
  S.inter_mem hs (S.compl_mem _ ht)

end SigmaPred

end BTierLeanTreeMirror.NativeImports.Nativizer04.SigmaPredicateCore
