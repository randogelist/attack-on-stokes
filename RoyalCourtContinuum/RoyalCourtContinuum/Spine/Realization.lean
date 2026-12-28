import RoyalCourtContinuum.Spine.Court
import RoyalCourtContinuum.Spine.Coordinates

/-! A single family of maps realizes every prescribed collection of
ultrafilter marginals. Finite tests suffice even on a singular carrier. -/
set_option autoImplicit false
namespace RoyalCourtContinuum
noncomputable section
open scoped Cardinal
universe u

variable {α : Type u}

private theorem finite_hits (U : Ultrafilter α) (s : Finset (Set α × Set α)) :
    ∃ x : α, ∀ e ∈ s, e.2 ∈ U → x ∈ e.2 := by
  classical
  have h : {x : α | ∀ e ∈ s, e.2 ∈ U → x ∈ e.2} ∈ U := by
    induction s using Finset.induction_on with
    | empty =>
      apply large_mono (show (Set.univ : Set α) ∈ U from U.toFilter.univ_sets)
      exact fun _ _ e he => (Finset.notMem_empty e he).elim
    | insert e s _ ih =>
      have he : {x : α | e.2 ∈ U → x ∈ e.2} ∈ U := by
        by_cases h : e.2 ∈ U
        · exact large_mono h (fun _ hx _ => hx)
        · apply large_mono (show (Set.univ : Set α) ∈ U from U.toFilter.univ_sets)
          exact fun _ _ hh => (h hh).elim
      apply large_mono (large_inter he ih)
      intro x hx a ha
      rcases Finset.mem_insert.mp ha with h | h
      · subst a
        exact hx.1
      · exact hx.2 a h
  exact Ultrafilter.nonempty_of_mem h

open Filter in
theorem ROYAL_COURT_SIMULTANEOUS_PROJECTIONS (α : Type u) [Infinite α] :
    ∃ f : Set α → α → α, ∀ D : Set α → Ultrafilter α,
      ∃ U : Ultrafilter α, ∀ A, U.map (f A) = D A := by
  classical
  obtain ⟨f,hf⟩ := independent_coordinates α
  refine ⟨f,?_⟩
  intro D
  have step (s : Finset (Set α × Set α)) :
      ∃ x : α, ∀ e ∈ s, e.2 ∈ D e.1 → f e.1 x ∈ e.2 := by
    let v (A : Set α) := Classical.choose (finite_hits (D A) s)
    obtain ⟨x,hx⟩ := hf (s.image Prod.fst) v
    refine ⟨x,?_⟩
    intro e he hm
    have hi : e.1 ∈ s.image Prod.fst := Finset.mem_image.mpr ⟨e,he,rfl⟩
    rw [hx e.1 hi]
    exact Classical.choose_spec (finite_hits (D e.1) s) e he hm
  let a (s : Finset (Set α × Set α)) := Classical.choose (step s)
  let L := Ultrafilter.of (atTop : Filter (Finset (Set α × Set α)))
  refine ⟨L.map a,?_⟩
  intro A
  apply Ultrafilter.eq_of_le
  apply Filter.le_def.mpr
  intro B hB
  change {s : Finset (Set α × Set α) | f A (a s) ∈ B} ∈ L
  have h : {s : Finset (Set α × Set α) | f A (a s) ∈ B} ∈
      (atTop : Filter (Finset (Set α × Set α))) := by
    apply mem_of_superset (mem_atTop ({(A,B)} : Finset (Set α × Set α)))
    intro s hs
    have he : (A,B) ∈ s := Finset.singleton_subset_iff.mp hs
    exact Classical.choose_spec (step s) (A,B) he hB
  exact Ultrafilter.of_le (atTop : Filter (Finset (Set α × Set α))) h

/-- Two distinct principal marginals already encode a whole family of subsets. -/
theorem point_card (α : Type u) [Infinite α] :
    #(Ultrafilter α) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #α) := by
  classical
  have hs : #(Set (Set α)) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #α) := by rw [Cardinal.mk_set, Cardinal.mk_set]
  apply le_antisymm
  · let code : Ultrafilter α → Set (Set α) := fun U => {A | A ∈ U}
    have hin : Function.Injective code := by
      intro U V he
      exact Ultrafilter.ext fun A => Set.ext_iff.mp he A
    exact (Cardinal.mk_le_of_injective hin).trans_eq hs
  · obtain ⟨a,b,hab⟩ := exists_pair_ne α
    obtain ⟨f,hf⟩ := ROYAL_COURT_SIMULTANEOUS_PROJECTIONS α
    let bits (U : Ultrafilter α) : Set (Set α) := {A | ({a} : Set α) ∈ U.map (f A)}
    have onto : Function.Surjective bits := by
      intro S
      let D (A : Set α) : Ultrafilter α := pure (if A ∈ S then a else b)
      obtain ⟨U,hU⟩ := hf D
      refine ⟨U,Set.ext fun A => ?_⟩
      change ({a} : Set α) ∈ U.map (f A) ↔ A ∈ S
      rw [hU A]
      by_cases h : A ∈ S
      · simp [D,h]
      · simp [D,h,Ne.symm hab]
    exact hs.symm.trans_le (Cardinal.mk_le_of_surjective onto)

end
end RoyalCourtContinuum
