import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.SUB_PACKAGE_MAIN

/-! Final FDSP2 receiver for the established AX07 output.

This module deliberately does not import the unfinished implementation
packages AX01–AX06. It consumes only their mathematical outputs needed by
the frozen FDSP2 root: series summability and finite relation fibres.
It uses the verified AX07 public endpoint, not the older shared proof.
This receiver is prepared source pending its own native work check. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Exact FDSP2 root receiver from AX04 summability and AX06 finite fibres.
AX07 is supplied by its locally discharged public theorem. -/
theorem FRONTDOOR_SPECIALISATION_2_of_summable_and_finite_fibers
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hsummable :
      ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
        DirichletLSeriesSummable b σ)
    (hfinite :
      ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
        DirichletFiniteRelationFibers b σ K) :
    FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_TARGET K := by
  intro b σ hb hs ht
  exact
    ⟨hsummable b σ hb hs ht,
      AX_COUNTABLE_RELATION_EXCLUSION_of_endpoint K b σ
        (hfinite b σ hb hs ht)⟩

end NumberTheory.FrontdoorSpecialisation2
