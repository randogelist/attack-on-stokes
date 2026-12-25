import Mo152672.Spine.S04a_SmoothProductRule

/-!
# B2b-A — ordered-word Leibniz expansion

This is the algebraic core of the higher-order product rule. It is
deliberately formulated for an arbitrary ordered word of derivation
operators. No commutation of operators is assumed.

The word order is preserved in each selected subword. Grouping the
resulting terms by multi-index is a later, separate smooth-commutation
step.
-/

namespace OMA.S_mo_152672.Spine

variable {ι X R : Type*}
variable [AddCommMonoid R] [Mul R]

/-- Apply an ordered list of derivation operators, with the same foldr
nesting convention as the frozen partialIter definition. -/
def orderedWordDeriv (D : ι → (X → R) → (X → R)) :
    List ι → (X → R) → (X → R)
  | [], f => f
  | i :: w, f => D i (orderedWordDeriv D w f)

/-- All order-preserving ways to distribute the positions of a word
between the left and right factors. -/
def orderedWordSplits : List ι → List (List ι × List ι)
  | [] => [([], [])]
  | i :: w =>
      (orderedWordSplits w).map (fun p => (i :: p.1, p.2)) ++
      (orderedWordSplits w).map (fun p => (p.1, i :: p.2))

/-- The product term associated with one ordered split. -/
def orderedWordTerm (D : ι → (X → R) → (X → R))
    (f g : X → R) (p : List ι × List ι) : X → R :=
  orderedWordDeriv D p.1 f * orderedWordDeriv D p.2 g

private theorem orderedWordDeriv_list_sum
    (D : ι → (X → R) → (X → R))
    (hadd : ∀ i f g, D i (f + g) = D i f + D i g)
    (hzero : ∀ i, D i 0 = 0)
    (i : ι) (l : List (X → R)) :
    D i l.sum = (l.map (D i)).sum := by
  induction l with
  | nil => simp [hzero]
  | cons a l ih => simp [hadd, ih]

/-- Exact ordered-subset Leibniz identity for any family of additive
derivation operators satisfying the first-order product rule. -/
theorem orderedWord_leibniz
    (D : ι → (X → R) → (X → R))
    (hadd : ∀ i f g, D i (f + g) = D i f + D i g)
    (hzero : ∀ i, D i 0 = 0)
    (hmul : ∀ i f g, D i (f * g) = D i f * g + f * D i g)
    (w : List ι) (f g : X → R) :
    orderedWordDeriv D w (f * g) =
      ((orderedWordSplits w).map (orderedWordTerm D f g)).sum := by
  induction w with
  | nil => simp [orderedWordDeriv, orderedWordSplits, orderedWordTerm]
  | cons i w ih =>
      change D i (orderedWordDeriv D w (f * g)) =
        ((orderedWordSplits (i :: w)).map
          (orderedWordTerm D f g)).sum
      rw [ih, orderedWordDeriv_list_sum D hadd hzero i]
      have hterm (p : List ι × List ι) :
          D i (orderedWordTerm D f g p) =
            orderedWordTerm D f g (i :: p.1, p.2) +
              orderedWordTerm D f g (p.1, i :: p.2) := by
        simpa [orderedWordTerm, orderedWordDeriv] using
          hmul i (orderedWordDeriv D p.1 f) (orderedWordDeriv D p.2 g)
      calc
        ((List.map (D i ∘ orderedWordTerm D f g) (orderedWordSplits w)).sum)
            =
          (List.map
            (fun p => orderedWordTerm D f g (i :: p.1, p.2) +
              orderedWordTerm D f g (p.1, i :: p.2))
            (orderedWordSplits w)).sum := by
              apply List.sum_congr
              intro p hp
              exact hterm p
        _ =
          ((orderedWordSplits (i :: w)).map
            (orderedWordTerm D f g)).sum := by
              simp [orderedWordSplits, List.map_append, List.sum_append]

end OMA.S_mo_152672.Spine
