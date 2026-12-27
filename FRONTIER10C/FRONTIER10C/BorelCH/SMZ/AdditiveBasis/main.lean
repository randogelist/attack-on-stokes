import FRONTIER10C.BorelCH.SMZ.AdditiveBasis.Spine.Forward
import FRONTIER10C.BorelCH.SMZ.AdditiveBasis.Spine.Reverse

namespace FRONTIER10C.BorelCH.SMZ.AdditiveBasis

open scoped Pointwise

set_option autoImplicit false

/-- T09. Exact equivalence with the continuum hypothesis. -/
theorem main : T09_AdditiveEquivalence :=
  Iff.intro forward converse

theorem ch_iff_smzAdditiveBasis : CH ↔ SMZAdditiveBasis := main

theorem ch_iff_exists_smz_additive_basis :
    CH ↔ ∃ S : Set ℝ, StrongMeasureZero S ∧ Cardinal.mk ↥S = Cardinal.aleph 1 ∧
      S + S = Set.univ :=
  ch_iff_smzAdditiveBasis

theorem borelIsometry_iff_smzAdditiveBasis :
    BorelIsometry ↔ SMZAdditiveBasis :=
  ch_iff_borelIsometry.symm.trans ch_iff_smzAdditiveBasis

/-- The same set witnesses failure of Borel's conjecture. -/
theorem not_borelConjecture_of_basis (h : SMZAdditiveBasis) : ¬ BorelConjecture := by
  obtain ⟨S, hsmz, hsize, _⟩ := h
  intro hBC
  exact uncountable_of_aleph_one hsize (hBC S hsmz)

/-- T10. The equivalences stop at the basis property. -/
theorem chain : T10_AdditiveChain :=
  ⟨ch_iff_borelIsometry.symm, ch_iff_smzAdditiveBasis,
    borelIsometry_iff_smzAdditiveBasis, not_borelConjecture_of_basis⟩

/-- T12. Countable deletions are allowed after choosing the single witness S. -/
theorem ch_iff_countable_deletion :
    CH ↔ ∃ S : Set ℝ, StrongMeasureZero S ∧ Cardinal.mk ↥S = Cardinal.aleph 1 ∧
      SurvivesCountableDeletion S := by
  constructor
  · intro h
    obtain ⟨S, hsmz, hc, hf⟩ := basis_with_fibers h
    exact ⟨S, hsmz, hc, (fiber_criterion S).mpr hf⟩
  · rintro ⟨S, hsmz, hc, hs⟩
    exact ch_iff_smzAdditiveBasis.mpr
      ⟨S, hsmz, hc, sum_of_fibers ((fiber_criterion S).mp hs)⟩

theorem T12 : T12_DeletionEquivalence := ch_iff_countable_deletion

/-- T13. Every sum still has aleph one possible first summands. -/
theorem ch_iff_full_multiplicity :
    CH ↔ ∃ S : Set ℝ, StrongMeasureZero S ∧ Cardinal.mk ↥S = Cardinal.aleph 1 ∧
      ∀ D : Set ℝ, D.Countable → ∀ r : ℝ,
        Cardinal.mk ↥(sumFiber (S \ D) r) = Cardinal.aleph 1 := by
  constructor
  · intro h
    obtain ⟨S, hsmz, hc, hf⟩ := basis_with_fibers h
    refine ⟨S, hsmz, hc, ?_⟩
    intro D hd r
    exact aleph_one_of_ch h (fiber_after_deletion (hf r) hd)
  · rintro ⟨S, hsmz, hc, hn⟩
    apply ch_iff_countable_deletion.mpr
    refine ⟨S, hsmz, hc, ?_⟩
    intro D hd
    exact sum_of_fibers (fun r => uncountable_of_aleph_one (hn D hd r))

theorem T13 : T13_MultiplicityEquivalence := ch_iff_full_multiplicity

/-- The project isometry criterion reaches the same strengthened endpoint. -/
theorem borelIsometry_iff_full_multiplicity :
    BorelIsometry ↔ ∃ S : Set ℝ, StrongMeasureZero S ∧ Cardinal.mk ↥S = Cardinal.aleph 1 ∧
      ∀ D : Set ℝ, D.Countable → ∀ r : ℝ,
        Cardinal.mk ↥(sumFiber (S \ D) r) = Cardinal.aleph 1 :=
  ch_iff_borelIsometry.symm.trans ch_iff_full_multiplicity

end FRONTIER10C.BorelCH.SMZ.AdditiveBasis
