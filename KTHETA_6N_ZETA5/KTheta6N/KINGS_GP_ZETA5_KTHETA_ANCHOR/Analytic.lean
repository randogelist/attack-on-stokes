import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Signed
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Oscillation
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Diagonal

/-! Composition of the rank, parity and scheduled-order results. -/
namespace KThetaAnchor
open Filter
noncomputable section

/-- This implication concerns the brackets with the radii of the first
two ranks. The hypotheses on exterior powers are stated in Rank.Inputs. -/
theorem rank_to_scheduled (a : Rank.Inputs) (hκ : 0 < a.κ) :
    let d := fun n => |a.root 0 n - a.β|
    let e := fun n => |a.root 1 n - a.β|
    ∀ᶠ j in atTop,
      Parity.bracket a.β d e (Schedule.order (j+1)) ⊆
        Parity.bracket a.β d e (Schedule.order j) := by
  let d := fun n => |a.root 0 n - a.β|
  let e := fun n => |a.root 1 n - a.β|
  have hr : Parity.Ratios d e (Real.exp (-a.κ)) := Parity.of_edge_limits
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ))
    (Rank.distanceConst_pos a 0) (mul_pos (by norm_num : (0 : ℝ) < 8)
      (Rank.distanceConst_pos a 1)) (Rank.edgeScale_pos a) (Rank.edgeScale_ratio a)
    (Rank.edge_near a) (Rank.edge_far a)
  exact Diagonal.scheduled_nesting a.β hr

end
end KThetaAnchor
