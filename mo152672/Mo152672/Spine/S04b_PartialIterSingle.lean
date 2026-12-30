import Mo152672.Main

/-!
# S04b — exact single-coordinate adapter for partialIter

The original partialIter is a fold over List.finRange. This module proves
that a multi-index supported at one coordinate reduces to the original
partialDeriv, without changing the fold convention.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672

variable {d : ℕ}

private theorem foldr_eq_self_of_forall_eq_id
    {ι β : Type*} (l : List ι) (F : ι → β → β) (b : β)
    (hF : ∀ i ∈ l, F i = id) :
    l.foldr (fun i z => F i z) b = b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have ha : F a = id := hF a (by simp)
      have hl : ∀ i ∈ l, F i = id := fun i hi => hF i (by simp [hi])
      simp [List.foldr_cons, ha, ih hl]

private theorem foldr_eq_single_of_nodup
    {ι β : Type*} (l : List ι) (F : ι → β → β) (b : β) (i : ι)
    (hi : i ∈ l) (hnodup : l.Nodup)
    (hother : ∀ j ∈ l, j ≠ i → F j = id) :
    l.foldr (fun j z => F j z) b = F i b := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hnot, hnodupTail⟩
      rcases List.mem_cons.mp hi with hEq | hMem
      · subst a
        have htail : l.foldr (fun j z => F j z) b = b :=
          foldr_eq_self_of_forall_eq_id l F b
            (fun j hj => hother j (by simp [hj]) (by
              intro h
              subst j
              exact hnot hj))
        simp [List.foldr_cons, htail]
      · have hne : a ≠ i := by
          intro h
          subst a
          exact hnot hMem
        have hFa : F a = id := hother a (by simp) hne
        have htail : ∀ j ∈ l, j ≠ i → F j = id := fun j hj hji =>
          hother j (by simp [hj]) hji
        simp [List.foldr_cons, hFa, ih hMem hnodupTail htail]

/-- A multi-index supported at coordinate i with value one differentiates
exactly once in the original partialIter fold. -/
theorem partialIter_single
    (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    partialIter (Pi.single i 1) f = partialDeriv i f := by
  unfold partialIter
  let F : Fin d → ((EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ)) :=
    fun j => (partialDeriv j)^[if j = i then 1 else 0]
  have hother (j : Fin d) (hj : j ∈ List.finRange d) (hji : j ≠ i) :
      F j = id := by
    simp [F, hji]
  have hfold := foldr_eq_single_of_nodup
    (List.finRange d) F f i (List.mem_finRange i) (List.nodup_finRange d) hother
  have hFi : F i f = partialDeriv i f := by
    simp [F]
  simpa [F, Pi.single_apply, hFi] using hfold

end OMA.S_mo_152672.Spine
