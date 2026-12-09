import TheEndOfRH.Providers.Coverage

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

open scoped BigOperators

/-- AX12: integer sums of zero orders are zero, with no positivity assumption
on the Brauer exponents. The output excludes signed off-line orders. -/
theorem FINITE_HECKE_TO_ARTIN (H : StripLFamily) (A : ArtinOrderFamily)
    (P : BrauerOrderSupply H A) (h : FINITE_HECKE_GRH H) :
    FINITE_IMAGE_ARTIN_RH A := by
  intro L ρ hs ho
  by_contra hline
  apply ho
  rw [P.signed_identity L ρ hs]
  apply Finset.sum_eq_zero
  intro i _
  have hfactor : P.heckeOrder (P.factor L i) ρ = 0 := by
    by_contra hn
    exact hline (h (P.factor L i) ρ
      (show H.marked.nontrivialZero (P.factor L i) ρ from
        ⟨hs, P.order_readout (P.factor L i) ρ hs hn⟩))
  rw [hfactor, mul_zero]

end TheEndOfRH
