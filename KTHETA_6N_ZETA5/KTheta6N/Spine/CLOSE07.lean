import KTheta6N.Spine.CLOSE07Formula
import KTheta6N.Spine.KThetaH1UnscaledCircle

/-!
Exact circle interaction for the common frozen ten-arcsine witness.
This is an uncompiled candidate, not a theorem-level audit result.
The narrow ArcwiseSmoothing interface avoids importing an unrelated scalar-cap
proof. All analytical lemmas and their transitive dependencies remain subject
to native external Lean 4.34.0-rc1 compilation and axiom audit.
-/

open Filter
namespace KTheta.CLOSE07
noncomputable section

def commonU : ℝ → ℝ := H1ActualPotential.comparisonPotential

def commonI : ℝ := H1ComparisonSectionTransfer.triangularComparisonEnergy

/-- Derive exact interaction from the frozen arcwise smoothing proposition. -/
theorem interaction_of_arcwise (hlocal : CLOSE07Arcwise.ArcwiseSmoothing) :
    H1CircleAssembly.CircleInteractionBound commonU commonI := by
  apply H1UnscaledCircle.scaled_interaction_of_unscaled
  apply H1ActualBlocks.unscaled_of_eventual_actual_blocks
  filter_upwards [hlocal, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro x hx hd
  have hnpos : 0 < n := by omega
  exact H1ActualPotential.block_certificate_of_arc_smoothing n hnpos x hd
    (hn x hx hd)

/-- Source-level candidate for obligation 7 with no explicit hypotheses. -/
theorem interaction_common_witness :
    H1CircleAssembly.CircleInteractionBound commonU commonI :=
  interaction_of_arcwise CLOSE07Formula.arcwise_smoothing

end
end KTheta.CLOSE07
