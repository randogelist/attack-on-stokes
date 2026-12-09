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

theorem DIRICHLET_TO_CHARACTER (h : DIRICHLET_GRH)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    CHARACTER_RH χ := by
  intro ρ hs hz
  exact h q χ hp ρ hs.1 hs.2 hz

end TheEndOfRH
