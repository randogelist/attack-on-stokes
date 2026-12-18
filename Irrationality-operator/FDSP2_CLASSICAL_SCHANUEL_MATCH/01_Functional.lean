import PARTIAL_SCHANUEL.Core_uncompiled
import PARTIAL_SCHANUEL.DomainGeometry
import PARTIAL_SCHANUEL.BranchHolomorphy

/-!
The minimal FDSP2 analytic foundation used by the exact-strength classical
Schanuel match. This layer only re-exports/reuses existing branch definitions
and the FDSP2 germ-independence extraction.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.ClassicalSchanuelMatch

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper
open NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

/-- The selected branch family is algebraically independent as right-half
plane germs. The logarithmic shifts are pairwise distinct for rho > 0. -/
theorem selectedBranchGerms_independent
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hrho : 0 < rho) (hlambda : 0 < lambda) :
    AlgebraicIndependent ℂ
      (branchGerm b sigma c rho lambda hlambda) :=
  branchGerms_independent b sigma c hb rho lambda hrho hlambda

end NumberTheory.FrontdoorSpecialisation2.ClassicalSchanuelMatch

end
