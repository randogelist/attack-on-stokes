import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Cuts
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Active
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.TwoAnchors
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Selection
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Successor

/-! Second batch of arithmetic implications. -/
namespace KThetaAnchor
open Anchor

theorem two_anchor_result {x : ℝ} (D : Active.Data x) :
    (∀ J : ℕ, ∃ j ≥ J, 144/337 < max (score (cap j) x) (score (TwoAnchors.capFour j) x)) ∧
    (H3 x ∨ TwoAnchors.H4 x) :=
  ⟨TwoAnchors.BX08 (Active.BX06_cofinal D),
    TwoAnchors.anchor_alternative (Active.BX06_cofinal D)⟩

/-- A sufficient criterion at the prescribed anchor without any change in its scale. -/
theorem transition_of_changes {x : ℝ} (D : Active.Data x)
    (hc : ∀ J : ℕ, ∃ j ≥ J, score (TwoAnchors.capFour j) x ≠ 16/9 * score (cap j) x) :
    H3 x ∧ Farey.P3 x :=
  TwoAnchors.prescribed_transition (Active.BX06_cofinal D) hc

/-- The arithmetic conditions on the right are alternatives, each requiring
its own approximation hypotheses. Neither is asserted to hold at ζ(5). -/
theorem cofinal_criteria {x : ℝ} {U V : ℕ → ℤ} (hV : ∀ j, 0 < V j)
    (hr : Stability.Accurate x (Stability.ratio U V))
    (s : Lag.Selection) (hs : Lag.Accurate s x) :
    (Stability.Residues U V ↔ Lag.Pass s) ∧ (Lag.Pass s → Farey.P3 x) := by
  have he := Lag.BX14 s hs
  exact ⟨(Stability.BX04 hV hr).symm.trans he, fun h => Farey.H3_to_P3 (he.mpr h)⟩

end KThetaAnchor
