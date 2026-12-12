import BKQR_CERTIFICATE.Adaptive
import KTheta6N.Spine.PNTA_Consequences
import OddZetaConditional.Zeta3Native.BeukersReplay
import OddZetaConditional.Zeta3Native.Spine

/-!
The project already supplies the Beukers integrals, their denominator
clearing, and a proof of ψ(x) ∼ x. The latter suffices for the bound
needed by the integer forms. This uses the same PNT source as the
progression density proof, so the separate StrongPNT tree is unnecessary.
-/

namespace BKQ.Certificate.Strip
open Asymptotics Filter
open scoped Topology

private theorem psi_budget :
    ∀ᶠ x : ℝ in atTop, Chebyshev.psi x ≤ (Real.log (21 : ℝ) / 3) * x := by
  have hn : ∀ᶠ x : ℝ in atTop, x ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hx => hx.ne'
  have hlim : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (u := Chebyshev.psi) (v := fun x : ℝ => x) hn).mp
      WeakPNT''
  have hsmall := hlim.eventually (gt_mem_nhds Zeta3Native.one_lt_log_twentyone_div_three)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with x hx h
  exact ((div_lt_iff₀ hx).mp h).le

theorem apery_proved : AperyAtThree := by
  unfold AperyAtThree
  rw [Zeta3Native.riemannZeta_three_re_eq]
  exact Zeta3Native.irrational_of_beukers_and_denominator
    Zeta3Native.beukersEndpoints
    (Zeta3Native.denominatorBound_of_eventual_psi_budget psi_budget)

/-- The project proof of Apéry removes the order-three input for both outputs. -/
theorem zeta_and_checks_of_bkqrh (hp : PrimeLimitEvaluation) (hd : DiskBounds)
    (cx : CX_BKQRH) :
    (Irrational (riemannZeta 5).re ∧ Irrational (riemannZeta 7).re) ∧
    (∀ J N : ℕ, ∃ j ≥ J, ∃ X ≥ N, checkBoth j X = true) :=
  ⟨zeta_five_seven_of_bkqrh hp apery_proved hd cx,
   checkBoth_success hp apery_proved hd cx⟩

end BKQ.Certificate.Strip
