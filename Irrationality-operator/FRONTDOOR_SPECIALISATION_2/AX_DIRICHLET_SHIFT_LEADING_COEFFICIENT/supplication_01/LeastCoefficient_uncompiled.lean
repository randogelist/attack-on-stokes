import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.«main-endpoints».Endpoint_uncompiled

/-! B03.1; N02–N03. Exact finite-relation nonvanishing and Nat.find.
Initial construction, not natively compiled. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- The project relation is evaluation of Mathlib's linear combination. -/
theorem ax03_linearCombination_eval (g : DirichletLIndex →₀ ℂ) (n : ℕ) :
    (Finsupp.linearCombination ℂ dirichletCoefficient g) n =
      relationCoefficient g n := by
  classical
  simp [Finsupp.linearCombination_apply, relationCoefficient, Finsupp.sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem ax03_relation_zero
    (hzero : ∀ i, dirichletCoefficient i 0 = 0)
    (g : DirichletLIndex →₀ ℂ) : relationCoefficient g 0 = 0 := by
  classical
  simp [relationCoefficient, Finsupp.sum, hzero]

/-- The exact positive least coefficient needed by the frozen receiver. -/
theorem ax03_leastCoefficient
    (hind : LinearIndependent ℂ dirichletCoefficient)
    (hzero : ∀ i, dirichletCoefficient i 0 = 0)
    (g : DirichletLIndex →₀ ℂ) (hg : g ≠ 0) :
    ∃ N : ℕ, 1 ≤ N ∧ relationCoefficient g N ≠ 0 ∧
      ∀ n : ℕ, n < N → relationCoefficient g n = 0 := by
  classical
  have hex : ∃ n : ℕ, relationCoefficient g n ≠ 0 := by
    by_contra! hall
    apply hg
    apply (linearIndependent_iff.mp hind) g
    funext n
    simpa only [ax03_linearCombination_eval, Pi.zero_apply] using hall n
  let N := Nat.find hex
  have hN : relationCoefficient g N ≠ 0 := Nat.find_spec hex
  have hN0 : N ≠ 0 := by
    intro hz
    exact hN (by simpa [hz] using ax03_relation_zero hzero g)
  refine ⟨N, by omega, hN, ?_⟩
  intro n hn
  by_contra hne
  exact Nat.find_min hex (show n < Nat.find hex from hn) hne

end NumberTheory.FrontdoorSpecialisation2
