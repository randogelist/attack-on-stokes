import BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

/-!
# Native countable-cover logic

All results here concern predicates and natural indices only. The numeric
countable sum, infimum, ENNReal and canonical OuterMeasure carrier belong
to the receiving modules. No mathematical axiom or Mathlib import is added.
Prepared source; no native compiler receipt.
-/
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.CoverLogicCore

open BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

universe u

variable {D : Type u}

/-- The family covers the predicate; no measurability premise is needed. -/
def Covers (s : Pred D) (f : Nat → Pred D) : Prop :=
  subset s (iUnion f)

theorem covers_weaken {s t : Pred D} {f : Nat → Pred D}
    (hst : subset s t) (ht : Covers t f) : Covers s f :=
  fun {_} hx => ht (hst hx)

/-- Flatten a double cover using any enumeration that hits every pair. -/
theorem flatten_covers (s : Nat → Pred D) (f : Nat → Nat → Pred D)
    (enumerate : Nat → Nat × Nat)
    (hs : ∀ i j : Nat, ∃ n : Nat, enumerate n = (i, j))
    (hf : ∀ i, Covers (s i) (f i)) :
    Covers (iUnion s) (fun n => f (enumerate n).1 (enumerate n).2) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hf i hi)
  obtain ⟨n, hn⟩ := hs i j
  apply mem_iUnion.mpr
  refine ⟨n, ?_⟩
  rw [hn]
  exact hj

/-- A nonempty predicate on Nat has a least witness, by induction on a
finite witness bound. This proof uses neither Mathlib Nat.find nor choice
of a minimum supplied as an assumption. -/
theorem exists_first {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ j, j < n → ¬ P j := by
  classical
  have bounded : ∀ n : Nat, (∃ i, i ≤ n ∧ P i) →
      ∃ i, P i ∧ ∀ j, j < i → ¬ P j := by
    intro n
    induction n with
    | zero =>
      intro hb
      obtain ⟨i, hi, hp⟩ := hb
      have he : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      exact ⟨0, hp, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    | succ n ih =>
      intro hb
      by_cases hl : ∃ i, i ≤ n ∧ P i
      · exact ih hl
      · obtain ⟨i, hi, hp⟩ := hb
        have hie : i = n + 1 := by
          apply Nat.le_antisymm hi
          exact Nat.le_of_not_gt fun hlt => hl ⟨i, Nat.le_of_lt_succ hlt, hp⟩
        subst i
        exact ⟨n + 1, hp, fun j hj hjp => hl ⟨j, Nat.le_of_lt_succ hj, hjp⟩⟩
  obtain ⟨n, hn⟩ := h
  exact bounded n ⟨n, Nat.le_refl n, hn⟩

/-- First occurrence, expressed purely as a predicate. -/
def firstPiece (f : Nat → Pred D) (n : Nat) : Pred D :=
  fun x => f n x ∧ ∀ j, j < n → ¬ f j x

theorem firstPiece_subset (f : Nat → Pred D) (n : Nat) :
    subset (firstPiece f n) (f n) :=
  fun {_} h => h.1

theorem iUnion_firstPiece (f : Nat → Pred D) :
    iUnion (firstPiece f) = iUnion f := by
  apply funext
  intro x
  apply propext
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n, hn.1⟩
  · intro hx
    obtain ⟨n, hn, hfirst⟩ := exists_first (mem_iUnion.mp hx)
    exact mem_iUnion.mpr ⟨n, hn, hfirst⟩

end BTierLeanTreeMirror.NativeImports.Nativizer02.CoverLogicCore
