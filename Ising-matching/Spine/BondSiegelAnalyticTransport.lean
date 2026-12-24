import Spine.BondSiegelComplexDisk
import Mathlib.Analysis.Analytic.Composition

namespace IsingMatching

/-- Analyticity of the transported local inverse on the radius-two disk.
The inverse itself must be supplied by the analytic inverse theorem. -/
theorem BOND_COMPLEX_HOMOTOPY_ANALYTIC
    (F Psi : ℂ → ℂ) (u : ℂ) (rho : ℝ)
    (hc : 3 * ‖F u‖ < rho)
    (ha : ∀ w : ℂ, ‖w‖ < rho → AnalyticAt ℂ Psi w)
    (z : ℂ) (hz : ‖z‖ < 2) :
    AnalyticAt ℂ (fun t : ℂ => Psi ((1-t)*F u)) z := by
  have hinner : AnalyticAt ℂ (fun t : ℂ => (1-t)*F u) z :=
    (analyticAt_const.sub analyticAt_id).mul analyticAt_const
  have hout := ha ((1-z)*F u) (BOND_HOMOTOPY_DISK (F u) z rho hc hz)
  exact hout.comp hinner

end IsingMatching
