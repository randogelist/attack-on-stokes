import FDSP2_ANALYTIC_FOUNDATION.Core
import FDSP2_ANALYTIC_FOUNDATION.DomainGeometry
import FDSP2_ANALYTIC_FOUNDATION.BranchHolomorphy

/-!
The minimal FDSP2 analytic foundation used by the exact-strength classical
Schanuel match. This layer reuses existing branch definitions and germ
independence extraction.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.ClassicalSchanuelMatch

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper
open NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation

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
