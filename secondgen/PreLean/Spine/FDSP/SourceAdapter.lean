import FDSP2_HYPERTRANSCENDENCE.main

/-!
# secondgen adapter to the parent FDSP2 theorem source

This adapter exposes the parent theorem without copying its statement as a
new axiom. Its evidence remains bound to the exact parent source revision and
the parent's dependency audit. This adapter has not been compiled.
-/

noncomputable section

namespace Secondgen.FDSP

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper

/-- Exact parent FDSP2 functional-independence theorem, re-exported through
the secondgen namespace. This remains a function/germ statement over the
parent coefficient field, not a numerical odd-zeta independence theorem. -/
theorem hypertranscendence
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) (hb : 2 ≤ b) :
    letI : IsDomain (Generated untwisted b c.val) :=
      generated_domain untwisted hb c.property
    AlgebraicIndependent (coefficientField untwisted b c.val)
      (jetInField untwisted b c.val) :=
  FDSP2_HYPERTRANSCENDENCE b σ c hb

/-- Exact parent theorem for the continuum of positive dilations. -/
theorem continuum_dilations
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) (hb : 2 ≤ b) :
    letI : IsDomain (Generated untwisted b c.val) :=
      generated_domain untwisted hb c.property
    Cardinal.mk (Set.Ioi (0 : ℝ)) = Cardinal.continuum ∧
      AlgebraicIndependent (coefficientField untwisted b c.val)
        (jetInField untwisted b c.val ∘ dilationJet) :=
  FDSP2_CONTINUUM_DILATIONS b σ c hb

end Secondgen.FDSP
