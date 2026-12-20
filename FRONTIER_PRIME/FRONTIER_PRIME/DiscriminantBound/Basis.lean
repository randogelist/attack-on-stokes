import FRONTIER_PRIME.DegreeFactorization.RootFields

/-! Extract a rational basis of integral elements with uniformly bounded conjugates. -/

namespace FrontierPrime.DB
set_option autoImplicit false

theorem small_basis {K : Type} [Field K] [NumberField K]
    (hs : Submodule.span ℚ {x : K | IsIntegral ℤ x ∧
      ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ 2} = ⊤) :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K,
      (∀ i, IsIntegral ℤ (b i)) ∧ ∀ (i) (σ : K →ₐ[ℚ] ℂ), ‖σ (b i)‖ ≤ 2 := by
  let b := Module.Basis.ofSpan hs.ge
  letI := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  have hb (i : Fin (Module.finrank ℚ K)) :
      IsIntegral ℤ (b.reindex e i) ∧ ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (b.reindex e i)‖ ≤ 2 := by
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset hs.ge ⟨e.symm i, rfl⟩
  exact ⟨b.reindex e, fun i => (hb i).1, fun i => (hb i).2⟩

end FrontierPrime.DB
