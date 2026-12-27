import FRONTIER10C.BorelPartition.Spine.Statements

/-! Padding, disjoint unions and Borel restrictions of small partitions. -/

namespace FRONTIER10C.BorelPartition

open TopologicalSpace

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! Combining partitions without taking arbitrary unions of Borel sets. -/

section
variable {I J : Type}

theorem bp_infinite (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0) :
    Cardinal.aleph0 ≤ Cardinal.mk I := by
  rw [hI]
  exact Cardinal.aleph0_le_aleph _

theorem bp_prod_le {K : Type} (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    (hj : Cardinal.mk J ≤ Cardinal.mk I) (hk : Cardinal.mk K ≤ Cardinal.mk I) :
    Cardinal.mk (J × K) ≤ Cardinal.mk I := by
  simpa only [Cardinal.mk_prod, Cardinal.lift_id] using
    Cardinal.mul_le_of_le (bp_infinite hI) hj hk

variable [TopologicalSpace I]

theorem small_pad (hJ : Cardinal.mk J ≤ Cardinal.mk I) (P : J → Set (ℕ → I))
    (hp : ∀ j, BorelSet (P j) ∧ CountableAlphabet (P j))
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    SmallPartition (⋃ j, P j) := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hJ
  let Q : I → Set (ℕ → I) := fun i =>
    if h : i ∈ Set.range e then P (Classical.choose h) else ∅
  have he (j : J) : Q (e j) = P j := by
    have hr : e j ∈ Set.range e := ⟨j, rfl⟩
    dsimp only [Q]
    rw [dif_pos hr, e.injective (Classical.choose_spec hr)]
  have out (i : I) (hi : i ∉ Set.range e) : Q i = ∅ := by
    exact dif_neg hi
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro i
    by_cases hr : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hr
      rw [he]
      exact hp j
    · rw [out i hr]
      refine ⟨?_, ∅, Set.countable_empty, ?_⟩
      · letI : MeasurableSpace (ℕ → I) := borel (ℕ → I)
        exact MeasurableSet.empty
      · simp
  · intro i j hij
    by_cases hi : i ∈ Set.range e
    · by_cases hj : j ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hi
        obtain ⟨b, rfl⟩ := hj
        rw [he, he]
        exact hd a b (fun h => hij (congrArg e h))
      · rw [out j hj]
        simp
    · rw [out i hi]
      simp
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      by_cases hr : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hr
        rw [he] at hi
        exact Set.mem_iUnion.mpr ⟨j, hi⟩
      · rw [out i hr] at hi
        exact False.elim hi
    · intro hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨e j, by rw [he]; exact hj⟩

theorem small_single (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    {E : Set (ℕ → I)} (hE : BorelSet E) (h : CountableAlphabet E) :
    SmallPartition E := by
  have hu : Cardinal.mk Unit ≤ Cardinal.mk I := by
    exact (Cardinal.mk_le_aleph0 (α := Unit)).trans (bp_infinite hI)
  have := small_pad hu (fun _ : Unit => E) (fun _ => ⟨hE, h⟩)
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
  simpa only [Set.iUnion_const] using this

theorem small_glue (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    (hJ : Cardinal.mk J ≤ Cardinal.mk I) (P : J → Set (ℕ → I))
    (hp : ∀ j, SmallPartition (P j))
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    SmallPartition (⋃ j, P j) := by
  classical
  unfold SmallPartition at hp
  choose Q hQ using hp
  let R : J × I → Set (ℕ → I) := fun p => Q p.1 p.2
  have sub (j : J) (i : I) : Q j i ⊆ P j := by
    rw [← (hQ j).2.2]
    exact Set.subset_iUnion (Q j) i
  have hu : (⋃ p, R p) = ⋃ j, P j := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨j,i⟩, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨j, sub j i hi⟩
    · intro hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      rw [← (hQ j).2.2] at hj
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hj
      exact Set.mem_iUnion.mpr ⟨(j,i), hi⟩
  rw [← hu]
  apply small_pad (bp_prod_le (K := I) hI hJ le_rfl) R (fun p => (hQ p.1).1 p.2)
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  by_cases hab : a = b
  · subst b
    exact (hQ a).2.1 i j (fun e => h (by rw [e]))
  · exact (hd a b hab).mono (sub a i) (sub b j)

theorem small_restrict {E D : Set (ℕ → I)} (hE : SmallPartition E)
    (hD : BorelSet D) (h : D ⊆ E) : SmallPartition D := by
  letI : MeasurableSpace (ℕ → I) := borel (ℕ → I)
  obtain ⟨P, hp, hd, hu⟩ := hE
  refine ⟨fun i => P i ∩ D, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨A,hA,hpA⟩ := (hp i).2
    have h₁ : MeasurableSet (P i) := (hp i).1
    have h₂ : MeasurableSet D := hD
    exact ⟨h₁.inter h₂, A, hA, fun x hx => hpA x hx.1⟩
  · exact fun i j hij => (hd i j hij).mono Set.inter_subset_left Set.inter_subset_left
  · rw [← Set.iUnion_inter, hu, Set.inter_eq_self_of_subset_right h]

theorem small_two (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    {E D : Set (ℕ → I)} (hE : SmallPartition E) (hD : SmallPartition D)
    (hd : Disjoint E D) : SmallPartition (E ∪ D) := by
  let P : Bool → Set (ℕ → I) := fun b => if b then E else D
  have hu : (⋃ b, P b) = E ∪ D := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    · rintro (he | hd')
      · exact Set.mem_iUnion.mpr ⟨true, he⟩
      · exact Set.mem_iUnion.mpr ⟨false, hd'⟩
  rw [← hu]
  apply small_glue hI ((Cardinal.mk_le_aleph0 (α := Bool)).trans (bp_infinite hI)) P
  · intro b
    cases b
    · exact hD
    · exact hE
  · intro i j h
    cases i <;> cases j
    · exact False.elim (h rfl)
    · exact hd.symm
    · exact hd
    · exact False.elim (h rfl)

end

end
end FRONTIER10C.BorelPartition
