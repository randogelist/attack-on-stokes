import TheEndOfRH.Providers.Coverage

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

open scoped BigOperators

/-- AX11: a zero of a Hecke factor is a zero of its containing Dedekind product. -/
theorem DEDEKIND_TO_FINITE_HECKE (D : DedekindFamily)
    (H : StripLFamily) (P : FiniteHeckeDedekindProduct D H)
    (h : REPRESENTED_DEDEKIND_RH D) : FINITE_HECKE_GRH H := by
  intro L ρ hz
  change InCriticalStrip ρ ∧ H.value L ρ = 0 at hz
  obtain ⟨i, hi⟩ := P.contains L
  have hfactor : H.value (P.factor L i) ρ = 0 := by
    rw [hi]
    exact hz.2
  have hprod : (∏ j : Fin (P.count L), H.value (P.factor L j) ρ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hfactor
  have hzero : P.dedekindValue (P.extension L) ρ = 0 :=
    (P.product_identity L ρ hz.1).trans hprod
  exact h (P.extension L) ρ (P.zero_readout (P.extension L) ρ hz.1 hzero)

end TheEndOfRH
