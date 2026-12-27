import FRONTIER10C.BorelPartition.Spine.Refinement
import FRONTIER10C.BorelPartition.Spine.Cover

/-! The Borel partition dichotomy and monochromatic closed copies at ℵ_ω. -/

namespace FRONTIER10C.BorelPartition

open TopologicalSpace

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem T01 : T01_Dichotomy := by
  intro I ti di hI E hE
  constructor
  · by_cases hs : SmallPartition E
    · exact Or.inl hs
    · exact Or.inr (closedCopy_of_not_small hI hE hs)
  · exact fun h => small_excludes_copy hI h.1 h.2

theorem T02 : T02_Monochromatic := T02_of_T01 T01

theorem main : T01_T02 := ⟨T01, T02⟩

/-- For a Borel E, existence of a cover by countable-alphabet sets is
equivalent to existence of a disjoint Borel partition. The resulting
partition need not be subordinate to the given cover. -/
theorem small_iff_countableAlphabet_cover {I : Type} [TopologicalSpace I]
    [DiscreteTopology I] (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    {E : Set (ℕ → I)} (hE : BorelSet E) :
    SmallPartition E ↔
      ∃ P : I → Set (ℕ → I), (∀ i, CountableAlphabet (P i)) ∧ E ⊆ ⋃ i, P i := by
  constructor
  · rintro ⟨P, hp, _, hu⟩
    exact ⟨P, fun i => (hp i).2, hu.symm.le⟩
  · rintro ⟨P, hp, hu⟩
    exact (T01 I hI E hE).1.resolve_right (alphabet_cover_excludes_copy hI P hp hu)

/-- Every Borel cover of a set containing a closed copy has a member
whose intersection with that set still contains an ambient closed copy.
The covered set itself need not be Borel. -/
theorem cover_on_closedCopy {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    {E : Set (ℕ → I)} (hc : ClosedCopy E)
    (U : I → Set (ℕ → I)) (hb : ∀ a, BorelSet (U a))
    (hu : ∀ x ∈ E, ∃ a, x ∈ U a) : ∃ a, ClosedCopy (E ∩ U a) := by
  obtain ⟨f, hf, hr⟩ := hc
  have hv (a : I) : BorelSet (f ⁻¹' U a) :=
    hf.continuous.borel_measurable (hb a)
  obtain ⟨a, g, hg, hs⟩ := cover_of_T01 T01 hI (fun a => f ⁻¹' U a) hv
    (fun x => hu (f x) (hr ⟨x, rfl⟩))
  refine ⟨a, f ∘ g, hf.comp hg, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨hr ⟨g x, rfl⟩, hs ⟨x, rfl⟩⟩

end
end FRONTIER10C.BorelPartition
