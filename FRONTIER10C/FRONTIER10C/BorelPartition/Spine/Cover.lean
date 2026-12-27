import FRONTIER10C.BorelPartition.Spine.Diagonal
import FRONTIER10C.BorelPartition.Spine.Pullback

/-! Diagonal escape, exclusivity and the reduction of T02 to T01. -/

namespace FRONTIER10C.BorelPartition

open TopologicalSpace

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- No cover by countable alphabets can exhaust even one closed copy.
The double index lets the same argument treat a single partition and a
family of partitions. No regularity or disjointness is assumed of P. -/
theorem closedCopy_escape {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0) {E : Set (ℕ → I)}
    (hc : ClosedCopy E) (P : I × I → Set (ℕ → I))
    (hp : ∀ p, CountableAlphabet (P p)) :
    ∃ x ∈ E, ∀ p, x ∉ P p := by
  classical
  obtain ⟨f, hf, hr⟩ := hc
  have ha (p : I × I) : CountableAlphabet (f ⁻¹' P p) :=
    countableAlphabet_preimage hf (hp p)
  unfold CountableAlphabet at ha
  choose A hA using ha
  obtain ⟨x, hx⟩ := diagonal hI A (fun p => (hA p).1)
  refine ⟨f x, hr ⟨x, rfl⟩, ?_⟩
  intro p hxp
  obtain ⟨n, hn⟩ := hx p
  exact hn ((hA p).2 x hxp n)

/-- An arbitrary countable-alphabet cover rules out a closed copy. -/
theorem alphabet_cover_excludes_copy {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0) {E : Set (ℕ → I)}
    (P : I → Set (ℕ → I)) (hp : ∀ i, CountableAlphabet (P i))
    (hu : E ⊆ ⋃ i, P i) : ¬ ClosedCopy E := by
  intro hc
  obtain ⟨x, hx, hout⟩ :=
    closedCopy_escape hI hc (fun p => P p.1) (fun p => hp p.1)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hu hx)
  exact hout (i, i) hi

theorem small_excludes_copy {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0) {E : Set (ℕ → I)}
    (hs : SmallPartition E) : ¬ ClosedCopy E := by
  obtain ⟨P, hp, _, hu⟩ := hs
  exact alphabet_cover_excludes_copy hI P (fun i => (hp i).2) hu.symm.le

/-- The cover may overlap. Only its individual members must be Borel. -/
theorem cover_of_T01 (h : T01_Dichotomy)
    {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    (U : I → Set (ℕ → I)) (hb : ∀ a, BorelSet (U a))
    (hu : ∀ x, ∃ a, x ∈ U a) : ∃ a, ClosedCopy (U a) := by
  classical
  by_contra hn
  have hs (a : I) : SmallPartition (U a) :=
    (h I hI (U a) (hb a)).1.resolve_right (fun ha => hn ⟨a, ha⟩)
  unfold SmallPartition at hs
  choose P hp using hs
  have hall : ClosedCopy (Set.univ : Set (ℕ → I)) :=
    ⟨id, Topology.IsClosedEmbedding.id, Set.subset_univ _⟩
  obtain ⟨x, _, hout⟩ := closedCopy_escape hI hall
    (fun p => P p.1 p.2) (fun p => ((hp p.1).1 p.2).2)
  obtain ⟨a, ha⟩ := hu x
  rw [← (hp a).2.2] at ha
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  exact hout (a, i) hi

theorem T02_of_T01 (h : T01_Dichotomy) : T02_Monochromatic := by
  intro I ti di hI c hc
  obtain ⟨a, f, hf, hr⟩ := cover_of_T01 h hI (fun a => {x | c x = a}) hc
    (fun x => ⟨c x, rfl⟩)
  exact ⟨f, a, hf, fun x => hr ⟨x, rfl⟩⟩

end
end FRONTIER10C.BorelPartition
