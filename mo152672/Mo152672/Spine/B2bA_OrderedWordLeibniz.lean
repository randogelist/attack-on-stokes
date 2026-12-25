import Mo152672.Spine.S04a_SmoothProductRule

/-!
# B2b-A — ordered-word Leibniz expansion on an algebra

The carrier is an algebra A, not the unrestricted function space. This
allows instantiation on the smooth scalar subring, where totalized
Fréchet derivatives satisfy additivity and the product rule because
differentiability is built into the carrier.
-/

namespace OMA.S_mo_152672.Spine

variable {ι A : Type*}
variable [AddCommMonoid A] [Mul A]

def orderedWordDeriv (D : ι → A → A) : List ι → A → A
  | [], a => a
  | i :: w, a => D i (orderedWordDeriv D w a)

def orderedWordSplits : List ι → List (List ι × List ι)
  | [] => [([], [])]
  | i :: w =>
      (orderedWordSplits w).map (fun p => (i :: p.1, p.2)) ++
      (orderedWordSplits w).map (fun p => (p.1, i :: p.2))

def orderedWordTerm (D : ι → A → A) (a b : A)
    (p : List ι × List ι) : A :=
  orderedWordDeriv D p.1 a * orderedWordDeriv D p.2 b

private theorem orderedWordDeriv_list_sum
    (D : ι → A → A)
    (hadd : ∀ i a b, D i (a + b) = D i a + D i b)
    (hzero : ∀ i, D i 0 = 0)
    (i : ι) (l : List A) :
    D i l.sum = (l.map (D i)).sum := by
  induction l with
  | nil => simp [hzero]
  | cons a l ih => simp [hadd, ih]

theorem orderedWord_leibniz
    (D : ι → A → A)
    (hadd : ∀ i a b, D i (a + b) = D i a + D i b)
    (hzero : ∀ i, D i 0 = 0)
    (hmul : ∀ i a b, D i (a * b) = D i a * b + a * D i b)
    (w : List ι) (a b : A) :
    orderedWordDeriv D w (a * b) =
      ((orderedWordSplits w).map (orderedWordTerm D a b)).sum := by
  induction w with
  | nil => simp [orderedWordDeriv, orderedWordSplits, orderedWordTerm]
  | cons i w ih =>
      change D i (orderedWordDeriv D w (a * b)) =
        ((orderedWordSplits (i :: w)).map (orderedWordTerm D a b)).sum
      rw [ih, orderedWordDeriv_list_sum D hadd hzero i]
      have hterm (p : List ι × List ι) :
          D i (orderedWordTerm D a b p) =
            orderedWordTerm D a b (i :: p.1, p.2) +
              orderedWordTerm D a b (p.1, i :: p.2) := by
        simpa [orderedWordTerm, orderedWordDeriv] using
          hmul i (orderedWordDeriv D p.1 a) (orderedWordDeriv D p.2 b)
      have hmap :
          List.map (D i) ((orderedWordSplits w).map (orderedWordTerm D a b)) =
          List.map
            (fun p => orderedWordTerm D a b (i :: p.1, p.2) +
              orderedWordTerm D a b (p.1, i :: p.2))
            (orderedWordSplits w) := by
        calc
          _ = List.map (D i ∘ orderedWordTerm D a b) (orderedWordSplits w) := by
            rw [List.map_map]
          _ =
            List.map
              (fun p => orderedWordTerm D a b (i :: p.1, p.2) +
                orderedWordTerm D a b (p.1, i :: p.2))
              (orderedWordSplits w) := by
                apply List.map_congr_left
                intro p hp
                exact hterm p
      have hsum (l : List (List ι × List ι)) :
          (l.map (fun p => orderedWordTerm D a b (i :: p.1, p.2) +
            orderedWordTerm D a b (p.1, i :: p.2))).sum =
          (l.map (fun p => orderedWordTerm D a b (i :: p.1, p.2))).sum +
            (l.map (fun p => orderedWordTerm D a b (p.1, i :: p.2))).sum := by
        induction l with
        | nil => simp
        | cons p l ih => simp [ih, add_assoc]
      calc
        ((List.map (D i) ((orderedWordSplits w).map (orderedWordTerm D a b))).sum)
            =
          (List.map
            (fun p => orderedWordTerm D a b (i :: p.1, p.2) +
              orderedWordTerm D a b (p.1, i :: p.2))
            (orderedWordSplits w)).sum := by
              exact congrArg List.sum hmap
        _ =
          (List.map (fun p => orderedWordTerm D a b (i :: p.1, p.2))
            (orderedWordSplits w)).sum +
          (List.map (fun p => orderedWordTerm D a b (p.1, i :: p.2))
            (orderedWordSplits w)).sum := hsum (orderedWordSplits w)
        _ =
          ((orderedWordSplits (i :: w)).map (orderedWordTerm D a b)).sum := by
              simp [orderedWordSplits, List.map_append, List.sum_append,
                Function.comp_def]

end OMA.S_mo_152672.Spine
