import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Mass
import KTheta6N.Spine.PNTA_Consequences
import OddZetaConditional.Zeta3Native.BeukersReplay
import OddZetaConditional.Zeta3Native.Spine

/-!
The project already supplies the Beukers integrals, their denominator
clearing, and a proof of ψ(x) ∼ x. The latter suffices for the bound
needed by the integer forms. This uses the same PNT source as the
progression density proof, so the separate StrongPNT tree is unnecessary.
-/

namespace BKQ
open Asymptotics Filter
open scoped Topology

private theorem ozi_psi_budget :
    ∀ᶠ x : ℝ in atTop, Chebyshev.psi x ≤ (Real.log (21 : ℝ) / 3) * x := by
  have hn : ∀ᶠ x : ℝ in atTop, x ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hx => hx.ne'
  have hlim : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (u := Chebyshev.psi) (v := fun x : ℝ => x) hn).mp
      WeakPNT''
  have hsmall := hlim.eventually (gt_mem_nhds Zeta3Native.one_lt_log_twentyone_div_three)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with x hx h
  exact ((div_lt_iff₀ hx).mp h).le

theorem ozi_apery : AperyAtThree := by
  unfold AperyAtThree
  rw [Zeta3Native.riemannZeta_three_re_eq]
  exact Zeta3Native.irrational_of_beukers_and_denominator
    Zeta3Native.beukersEndpoints
    (Zeta3Native.denominatorBound_of_eventual_psi_budget ozi_psi_budget)

end BKQ
