import Mathlib

/-! Each finite family of tests partitions the points of α into finitely
many cells. An ultrafilter selects a nonempty cell, and all ultrafilters
selecting that cell receive the same representative. -/
set_option autoImplicit false
namespace RoyalCourtContinuum.Projection
open scoped Cardinal
universe u

/-- Every test is answered correctly for all ultrafilters simultaneously
on a large set of indices. Each individual sampler has finite range. -/
def CoherentSampler (α β : Type u) : Prop :=
  ∃ (V : Ultrafilter β) (q : β → Ultrafilter α → α),
    (∀ i, (Set.range (q i)).Finite) ∧
    ∀ A : Set α, {i | ∀ U : Ultrafilter α, q i U ∈ A ↔ A ∈ U} ∈ V

private theorem realizes_window {α : Type u} (U : Ultrafilter α) (s : Finset (Set α)) :
    ∃ x : α, ∀ A ∈ s, x ∈ A ↔ A ∈ U := by
  classical
  have up {P Q : Set α} (hp : P ∈ U) (hpq : P ⊆ Q) : Q ∈ U :=
    U.toFilter.sets_of_superset hp hpq
  have h : {x : α | ∀ A ∈ s, x ∈ A ↔ A ∈ U} ∈ U := by
    induction s using Finset.induction_on with
    | empty =>
      apply up (show (Set.univ : Set α) ∈ U from U.toFilter.univ_sets)
      exact fun _ _ A hA => (Finset.notMem_empty A hA).elim
    | insert A s _ ih =>
      have hA : {x : α | x ∈ A ↔ A ∈ U} ∈ U := by
        by_cases ha : A ∈ U
        · exact up ha (fun _ hx => ⟨fun _ => ha, fun _ => hx⟩)
        · have hc : Aᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr ha
          exact up hc (fun _ hx => ⟨fun h => (hx h).elim, fun h => (ha h).elim⟩)
      have both : {x : α | x ∈ A ↔ A ∈ U} ∩ {x : α | ∀ B ∈ s, x ∈ B ↔ B ∈ U} ∈ U :=
        U.toFilter.inter_sets hA ih
      apply up both
      intro x hx B hB
      rcases Finset.mem_insert.mp hB with he | hb
      · subst B
        exact hx.1
      · exact hx.2 B hb
  exact Ultrafilter.nonempty_of_mem h

/-- The value depends only on the membership pattern within the window. -/
theorem finite_sampler_with_dependence (α : Type u) [Infinite α] (s : Finset (Set α)) :
    ∃ q : Ultrafilter α → α, (Set.range q).Finite ∧
      (∀ A ∈ s, ∀ U : Ultrafilter α, q U ∈ A ↔ A ∈ U) ∧
      ∀ U W : Ultrafilter α, (∀ A ∈ s, A ∈ U ↔ A ∈ W) → q U = q W := by
  classical
  let cell (x : α) : Set ↥s := {a | x ∈ a.val}
  let key (U : Ultrafilter α) : Set ↥s := {a | a.val ∈ U}
  let pick : Set ↥s → α := Function.invFun cell
  refine ⟨fun U => pick (key U), ?_, ?_, ?_⟩
  · apply (Set.finite_range pick).subset
    rintro _ ⟨U, rfl⟩
    exact ⟨key U, rfl⟩
  · intro A hA U
    have hit : ∃ x, cell x = key U := by
      obtain ⟨x, hx⟩ := realizes_window U s
      exact ⟨x, Set.ext fun a => hx a.val a.property⟩
    have he : cell (pick (key U)) = key U := Function.invFun_eq hit
    exact Set.ext_iff.mp he ⟨A, hA⟩
  · intro U W h
    exact congrArg pick (show key U = key W from Set.ext fun a => h a.val a.property)

theorem finite_sampler (α : Type u) [Infinite α] (s : Finset (Set α)) :
    ∃ q : Ultrafilter α → α, (Set.range q).Finite ∧
      ∀ A ∈ s, ∀ U : Ultrafilter α, q U ∈ A ↔ A ∈ U := by
  obtain ⟨q, hq, ht, _⟩ := finite_sampler_with_dependence α s
  exact ⟨q, hq, ht⟩

open Filter in
/-- The construction also works at singular cardinals. -/
theorem sampler_with_windows_of_le {α β : Type u} [Infinite α]
    (h : (2 : Cardinal.{u}) ^ #α ≤ #β) :
    ∃ (V : Ultrafilter β) (q : β → Ultrafilter α → α),
      (∀ i, (Set.range (q i)).Finite) ∧
      (∀ A : Set α, {i | ∀ U : Ultrafilter α, q i U ∈ A ↔ A ∈ U} ∈ V) ∧
      ∀ i, ∃ s : Finset (Set α), ∀ U W : Ultrafilter α,
        (∀ A ∈ s, A ∈ U ↔ A ∈ W) → q i U = q i W := by
  classical
  have hc : #(Finset (Set α)) ≤ #β := by
    rw [Cardinal.mk_finset_of_infinite (Set α), Cardinal.mk_set]
    exact h
  obtain ⟨e⟩ := (Cardinal.le_def (Finset (Set α)) β).mp hc
  let r : β → Finset (Set α) := Function.invFun e
  have hr (s : Finset (Set α)) : r (e s) = s :=
    Function.leftInverse_invFun e.injective s
  let L := Ultrafilter.of (atTop : Filter (Finset (Set α)))
  let q (i : β) := Classical.choose (finite_sampler_with_dependence α (r i))
  have hq := fun i : β => Classical.choose_spec (finite_sampler_with_dependence α (r i))
  refine ⟨L.map e, q, fun i => (hq i).1, ?_, fun i => ⟨r i, (hq i).2.2⟩⟩
  intro A
  change {s : Finset (Set α) | ∀ U : Ultrafilter α, q (e s) U ∈ A ↔ A ∈ U} ∈ L
  have hlarge : {s : Finset (Set α) | ∀ U : Ultrafilter α, q (e s) U ∈ A ↔ A ∈ U} ∈
      (atTop : Filter (Finset (Set α))) := by
    apply mem_of_superset (mem_atTop ({A} : Finset (Set α)))
    intro s hs
    have ha : A ∈ r (e s) := by
      rw [hr]
      exact Finset.singleton_subset_iff.mp hs
    exact (hq (e s)).2.1 A ha
  exact Ultrafilter.of_le (atTop : Filter (Finset (Set α))) hlarge

theorem sampler_of_le {α β : Type u} [Infinite α] [Infinite β]
    (h : (2 : Cardinal.{u}) ^ #α ≤ #β) : CoherentSampler α β := by
  obtain ⟨V, q, hf, ht, _⟩ := sampler_with_windows_of_le h
  exact ⟨V, q, hf, ht⟩

end RoyalCourtContinuum.Projection
