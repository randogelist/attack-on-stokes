import TheEndOfRH.Providers.Coverage

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

open scoped BigOperators

/-- AX13: use the actual abelian product containing each primitive factor. -/
theorem ABELIAN_TO_DIRICHLET (P : CyclotomicFactorizationSupply)
    (h : ABELIAN_DEDEKIND_RH) : DIRICHLET_GRH := by
  intro q _ χ hp ρ hlo hhi hz
  obtain ⟨K, f, nf, hK⟩ := P q χ hp
  letI : Field K := f
  letI : NumberField K := nf
  have hK' : AbelianOverQ K ∧ Nonempty (AbelianDirichletProduct χ K) := hK
  obtain ⟨hab, ⟨D⟩⟩ := hK'
  obtain ⟨i, hi⟩ := D.contains
  have hfactor : (D.factors i).value ρ = 0 := by
    rw [hi]
    exact hz
  have hprod : (∏ j : Fin D.count, (D.factors j).value ρ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hfactor
  have hzero : D.continuation.value ρ = 0 :=
    (D.product_identity ρ ⟨hlo, hhi⟩).trans hprod
  exact (h K hab).2 D.continuation ρ ⟨hlo, hhi⟩ hzero

end TheEndOfRH
