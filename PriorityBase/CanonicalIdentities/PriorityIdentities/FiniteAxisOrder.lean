namespace PriorityIdentities.FiniteAxisOrder

variable {d : Nat} (le : Fin d → Fin d → Bool)

/-- Sort the complete finite enumeration of axes using a total comparator. -/
def axes : List (Fin d) := (List.finRange d).mergeSort le

private theorem length_axes : (axes le).length = d := by simp [axes]

private theorem mem_axes (a : Fin d) : a ∈ axes le :=
  List.mem_mergeSort.mpr (List.mem_finRange a)

private theorem nodup_axes : (axes le).Nodup :=
  (List.mergeSort_perm (List.finRange d) le).symm.nodup (List.nodup_finRange d)

/-- Axis at the given rank in the sorted enumeration. -/
def axisAt (i : Fin d) : Fin d :=
  (axes le)[i.val]'(by simpa only [length_axes] using i.isLt)

/-- Rank of an axis in the sorted enumeration. -/
def rank (a : Fin d) : Fin d :=
  ⟨(axes le).idxOf a, by
    simpa only [length_axes] using List.idxOf_lt_length_of_mem (mem_axes le a)⟩

theorem rank_axisAt (i : Fin d) : rank le (axisAt le i) = i :=
  Fin.ext ((nodup_axes le).idxOf_getElem i.val _)

theorem axisAt_rank (a : Fin d) : axisAt le (rank le a) = a :=
  List.getElem_idxOf _

private theorem pairwise_axes
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) : (axes le).Pairwise (fun a b => le a b) :=
  List.pairwise_mergeSort trans total (List.finRange d)

theorem ordered (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) {i j : Fin d} (h : i < j) :
    le (axisAt le i) (axisAt le j) :=
  List.pairwise_iff_getElem.mp (pairwise_axes le trans total) i.val j.val _ _ h

/-- An ordered enumeration containing each axis exactly once is the sorted enumeration. -/
theorem unique (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a)
    (antisymm : ∀ a b, le a b → le b a → a = b)
    (f : Fin d → Fin d) (injective : ∀ {i j}, f i = f j → i = j)
    (surjective : ∀ a, ∃ i, f i = a)
    (ordered : ∀ i j, i < j → le (f i) (f j)) : axisAt le = f := by
  have nodup : (List.ofFn f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simpa only [List.getElem_ofFn] using fun h =>
      (Nat.ne_of_lt hij) (congrArg Fin.val (injective (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) h))
  have perm : (axes le).Perm (List.ofFn f) :=
    (List.perm_ext_iff_of_nodup (nodup_axes le) nodup).mpr fun a =>
      ⟨fun _ => List.mem_ofFn.mpr (surjective a), fun _ => mem_axes le a⟩
  have sorted : (List.ofFn f).Pairwise (fun a b => le a b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simpa only [List.getElem_ofFn] using ordered ⟨i, hi⟩ ⟨j, hj⟩ hij
  have same := List.Perm.eq_of_pairwise (fun a b _ _ => antisymm a b)
    (pairwise_axes le trans total) sorted perm
  funext i
  simp [axisAt, same]

end PriorityIdentities.FiniteAxisOrder
