import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.SubAxioms_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_01.CubicMajorant_uncompiled

/-! AX04.01 independent discharge target. Prepared, not native verified. -/

noncomputable section
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax04_cubicMajorant_provided : AX04_CubicMajorant := by
  have hfun : ax04CubicMajorant = (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
    funext n
    rfl
  unfold AX04_CubicMajorant
  exact Eq.mp
    (congrArg (fun f : ℕ → ℝ => HasSum f dirichletLBound) hfun)
    ax04_cubicMajorant_hasSum

end NumberTheory.FrontdoorSpecialisation2
