import FRONTIER10C.BorelCH.SMZ.AdditiveBasis.Spine.Selection

namespace FRONTIER10C.BorelCH.SMZ.AdditiveBasis

set_option autoImplicit false

theorem aleph_one_of_ch {S : Set ℝ} (h : CH) (hu : ¬ S.Countable) :
    Cardinal.mk ↥S = Cardinal.aleph 1 :=
  (full_cardinality h hu).trans (show Cardinal.mk ℝ = Cardinal.aleph 1 from h)

/-- The set is fixed before any lengths, deletions or target sums are given. -/
theorem basis_with_fibers (h : CH) :
    ∃ S : Set ℝ, StrongMeasureZero S ∧ Cardinal.mk ↥S = Cardinal.aleph 1 ∧
      ∀ r : ℝ, ¬ (sumFiber S r).Countable := by
  classical
  choose U ho hd hcover using interval_budget
  obtain ⟨S, hf, he⟩ := selection_with_fibers h U ho hd
  refine ⟨S, ?_, aleph_one_of_ch h (uncountable_of_fibers hf), hf⟩
  intro ε hε
  exact hcover ε hε S (he ε)

/-- T07 follows by forgetting the multiplicity of each representation. -/
theorem forward : T07_AdditiveForward := by
  intro h
  obtain ⟨S, hsmz, hc, hf⟩ := basis_with_fibers h
  exact ⟨S, hsmz, hc, sum_of_fibers hf⟩

end FRONTIER10C.BorelCH.SMZ.AdditiveBasis
