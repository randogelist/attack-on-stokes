import FDSP2_HYPERTRANSCENDENCE.main

/-!
# FDSP2 ordinary AX donor for OZDI PreLean

The uploaded master register lists the FDSP2 hypertranscendence and
ordinary-germ endpoints as A06, A10 and A11. In the current
attack-on-stokes source these are available as theorem declarations,
so this adapter imports the theorem source instead of duplicating
them as new axioms.

This module supplies germ-level inputs only. It does not assert
numerical algebraic independence at the Apéry point.
-/ 

noncomputable section

namespace FDSNOZDITransfer.PreLean.FDSP2Inputs

open NumberTheory.FrontdoorSpecialisation2.Hyper

/-- A06 donor: the deformed FDSP2 hypertranscendence theorem. -/
theorem ax06_fdsp2_hypertranscendence
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) (hb : 2 ≤ b) :
    letI : IsDomain (Generated untwisted b c.val) :=
      generated_domain untwisted hb c.property
    AlgebraicIndependent (coefficientField untwisted b c.val)
      (jetInField untwisted b c.val) :=
  FDSP2_HYPERTRANSCENDENCE b σ c hb

/-- A10 donor: joint right-half-plane germ independence. -/
theorem ax10_fdsp2_hypertranscendence_germs
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ) (hb : 2 ≤ b) :
    AlgebraicIndependent ℂ
      (Sum.elim (fun j => germ
        (jetValue untwisted (weightFunction b c.val) j)) baseGerm) :=
  FDSP2_HYPERTRANSCENDENCE_GERMS b σ c hb

/-- A11 donor: ordinary coordinate/shifted-derivative subfamily. -/
theorem ax11_ordinary_with_argument :
    AlgebraicIndependent ℂ baseGerm :=
  ordinary_with_argument

end FDSNOZDITransfer.PreLean.FDSP2Inputs
