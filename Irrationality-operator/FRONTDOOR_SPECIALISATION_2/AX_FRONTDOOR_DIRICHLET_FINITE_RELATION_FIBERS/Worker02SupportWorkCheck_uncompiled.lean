import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.supplication_01.Worker02SignedExpansion_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.supplication_05.Worker02ScalarIdentity_uncompiled

namespace NumberTheory.FrontdoorSpecialisation2

/-- The scalar identity has no research hypotheses. -/
theorem ax06_worker02_sa03_workcheck (K : Type*) [Field K] [Algebra K ℂ] :
    AX06_SA03_OPTION_SCALAR_IDENTITY K :=
  ax06_worker02_sa03_native K

/-- The signed expansion needs only the convergence conjunct of AX04. -/
theorem ax06_worker02_sa01_workcheck
    (hs : ∀ (b : ℕ) (σ : ℝ), 2 ≤ b → 0 < σ → σ < 1 →
      DirichletLSeriesSummable b σ) :
    AX06_SA01_SIGNED_EXPANSION :=
  ax06_worker02_sa01_of_summable hs

#print axioms ax06_worker02_sa03_workcheck
#print axioms ax06_worker02_sa01_workcheck

end NumberTheory.FrontdoorSpecialisation2
