import FRONTIER10C.BorelCH.SMZ.AdditiveBasis.Spine.Statements

namespace FRONTIER10C.BorelCH.SMZ.AdditiveBasis

open scoped Pointwise

set_option autoImplicit false

theorem uncountable_of_aleph_one {S : Set ℝ}
    (hsize : Cardinal.mk ↥S = Cardinal.aleph 1) : ¬ S.Countable := by
  intro hc
  have hle : Cardinal.mk ↥S ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hc
  rw [hsize] at hle
  exact Cardinal.aleph0_lt_aleph_one.not_ge hle

theorem uncountable_of_fibers {S : Set ℝ}
    (hf : ∀ r : ℝ, ¬ (sumFiber S r).Countable) : ¬ S.Countable := by
  intro hc
  apply hf 0
  refine hc.mono ?_
  intro x hx
  exact hx.1

theorem sum_of_fibers {S : Set ℝ}
    (hf : ∀ r : ℝ, ¬ (sumFiber S r).Countable) : S + S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro r
  by_contra hmiss
  apply hf r
  refine (Set.countable_empty (α := ℝ)).mono ?_
  intro x hx
  change x ∈ S ∧ r - x ∈ S at hx
  have he : x + (r - x) = r := by rw [add_comm, sub_add_cancel]
  exact (hmiss (Set.mem_add.mpr ⟨x, hx.1, r - x, hx.2, he⟩)).elim

/-- Deleting D loses only first summands in D or in the reflection r - D. -/
theorem fiber_after_deletion {S D : Set ℝ} {r : ℝ}
    (hf : ¬ (sumFiber S r).Countable) (hd : D.Countable) :
    ¬ (sumFiber (S \ D) r).Countable := by
  intro hc
  apply hf
  refine ((hd.union (hd.image (fun z : ℝ => r - z))).union hc).mono ?_
  intro x hx
  change x ∈ S ∧ r - x ∈ S at hx
  by_cases h₁ : x ∈ D
  · exact Or.inl (Or.inl h₁)
  by_cases h₂ : r - x ∈ D
  · exact Or.inl (Or.inr ⟨r - x, h₂, sub_sub_cancel r x⟩)
  exact Or.inr ⟨⟨hx.1, h₁⟩, ⟨hx.2, h₂⟩⟩

/-- T11 holds for every set of reals, without CH or a covering assumption. -/
theorem fiber_criterion (S : Set ℝ) :
    SurvivesCountableDeletion S ↔ ∀ r : ℝ, ¬ (sumFiber S r).Countable := by
  constructor
  · intro hs r hc
    have hr : r ∈ (S \ sumFiber S r) + (S \ sumFiber S r) := by
      rw [hs (sumFiber S r) hc]
      exact Set.mem_univ r
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp hr
    have he : r - x = y := by linarith only [hxy]
    have hmem : r - x ∈ S := by
      rw [he]
      exact hy.1
    exact hx.2 ⟨hx.1, hmem⟩
  · intro hf D hd
    exact sum_of_fibers (fun r => fiber_after_deletion (hf r) hd)

theorem T11 : T11_FiberCriterion := fiber_criterion

end FRONTIER10C.BorelCH.SMZ.AdditiveBasis
