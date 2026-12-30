import Mo152672.Spine.B2bB_SmoothDerivationAlgebra
import Mo152672.Spine.S03_PartialIterFold

/-!
# B2b-C — identify the smooth ordered word with the frozen partialIter

The word is obtained by expanding each coordinate block into α i copies,
in the exact List.finRange order. This adapter does not permute coordinate
derivatives and therefore does not require mixed-partial commutation.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672

variable {d : ℕ}

/-- The coordinate word underlying the frozen partialIter fold. -/
def partialIterWord (α : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap (fun i => List.replicate (α i) i)

private theorem orderedWordDeriv_append
    {ι A : Type*} (D : ι → A → A) (l₁ l₂ : List ι) (a : A) :
    orderedWordDeriv D (l₁ ++ l₂) a =
      orderedWordDeriv D l₁ (orderedWordDeriv D l₂ a) := by
  induction l₁ with
  | nil => rfl
  | cons i l ih => simp [orderedWordDeriv, ih]

private theorem orderedWordDeriv_replicate
    {ι A : Type*} (D : ι → A → A) (i : ι) (n : ℕ) (a : A) :
    orderedWordDeriv D (List.replicate n i) a = (D i)^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ]
      simp [orderedWordDeriv, ih, Function.iterate_succ_apply']

private theorem orderedWordDeriv_flatMap
    {ι A : Type*} (D : ι → A → A) (l : List ι)
    (w : ι → List ι) (a : A) :
    orderedWordDeriv D (l.flatMap w) a =
      l.foldr (fun i z => orderedWordDeriv D (w i) z) a := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      simp only [List.flatMap_cons, orderedWordDeriv_append, List.foldr_cons]
      rw [ih]

/-- On the smooth scalar subtype, the ordered word generated from α is
exactly the original partialIter function. -/
theorem orderedWordDeriv_eq_partialIter
    (α : Fin d → ℕ) (f : SmoothScalar d) :
    ((orderedWordDeriv smoothPartialDeriv (partialIterWord α) f :
      SmoothScalar d) : SmoothEuc d) = partialIter α f.1 := by
  rw [partialIter_eq_partialFold]
  simp [partialIterWord, orderedWordDeriv_flatMap,
    orderedWordDeriv_replicate, partialFold]

end OMA.S_mo_152672.Spine
