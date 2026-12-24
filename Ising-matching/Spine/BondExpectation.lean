import Spine.BondPivotal
open scoped BigOperators
namespace IsingMatching
noncomputable def bernoulliExpectation {E : Type*} [DecidableEq E]
    (S : Finset E) (f : Finset E → ℝ) (p : ℝ) : ℝ :=
  ∑ A ∈ S.powerset, f A * p^A.card * (1-p)^(S.card-A.card)
theorem BERNOULLI_EXPECTATION_EMPTY {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (p : ℝ) : bernoulliExpectation ∅ f p = f ∅ := by
  simp [bernoulliExpectation]
theorem BERNOULLI_EXPECTATION_MONO {E : Type*} [DecidableEq E]
    (S : Finset E) (f g : Finset E → ℝ) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hfg : ∀ A ⊆ S, f A ≤ g A) :
    bernoulliExpectation S f p ≤ bernoulliExpectation S g p := by
  unfold bernoulliExpectation
  apply Finset.sum_le_sum
  intro A hA
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hfg A (Finset.mem_powerset.mp hA)) (pow_nonneg hp.1 _))
    (pow_nonneg (sub_nonneg.mpr hp.2) _)
theorem BERNOULLI_EXPECTATION_STRICT {E : Type*} [DecidableEq E]
    (S : Finset E) (f g : Finset E → ℝ) (p : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hfg : ∀ A ⊆ S, f A ≤ g A) (hstrict : ∃ A ⊆ S, f A < g A) :
    bernoulliExpectation S f p < bernoulliExpectation S g p := by
  obtain ⟨A,hA,hlt⟩ := hstrict
  unfold bernoulliExpectation
  apply Finset.sum_lt_sum
  · intro B hB
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hfg B (Finset.mem_powerset.mp hB)) (pow_nonneg hp.1.le _))
      (pow_nonneg (sub_pos.mpr hp.2).le _)
  · exact ⟨A,Finset.mem_powerset.mpr hA,
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt (pow_pos hp.1 _))
        (pow_pos (sub_pos.mpr hp.2) _)⟩
theorem BOND_EXPECTATION_IDENTITY (R : ℕ) (p : ℝ) :
    bondW R p = bernoulliExpectation (bondEdges R) (bondIndicator R) p := by
  classical
  unfold bondW bernoulliExpectation
  apply Finset.sum_congr rfl
  intro A hA
  by_cases h : boundaryConnected R A <;> simp [bondIndicator,h]
end IsingMatching
