import KTheta6N.Spine.KThetaH1ActualFieldTail
import KTheta6N.Spine.KThetaObligation09Offset

/-!
Obligation 9, scoped to the exact witness shared by obligations 8--10.
Candidate for external Lean 4.34.0-rc1.  This file and its imports have not
been compiled or axiom-audited in this workspace.  Its ordinary hypotheses
are solely t ≥ 6; there is no project-specific research premise in the
theorem type.  No root irrationality or other obligation is claimed.
-/

namespace KTheta.Obligation09
noncomputable section

def commonU : ℝ → ℝ := H1ActualPotential.comparisonPotential
def commonM : ℝ := H1EnergyScalarBridge.offset - 157/100

/-- Quantitative version of the exact frozen tail premise. -/
theorem tail_gap (t : ℝ) (ht : 6 ≤ t) :
    (109/50 - 5/55296 : ℝ) ≤
      commonM - (H1CircleAssembly.TotalPotential commonU t + t) := by
  have htpos : 0 < t := by linarith
  have ht2 : 36 ≤ t^2 := by nlinarith [sq_nonneg (t-6)]
  have hden : 0 < 1536*t^2 := by positivity
  have herror : 5/(1536*t^2) ≤ (5/55296 : ℝ) := by
    apply (div_le_iff₀ hden).2
    nlinarith
  have hmajor := H1ActualFieldTail.totalPotential_le t (by linarith)
  have hlog := Real.log_le_sub_one_of_pos htpos
  have hpi : (0 : ℝ) ≤ (Real.pi-3)*t :=
    mul_nonneg (by linarith [Real.pi_gt_three]) (le_of_lt htpos)
  have hbound :
      H1CircleAssembly.TotalPotential commonU t + t ≤
        -(75/4 : ℝ) + 5/55296 := by
    dsimp only [commonU]
    nlinarith
  have hoffset := Obligation09Offset.offset_lower
  dsimp only [commonM]
  nlinarith

/-- Obligation 9, with the same U and M used by the common witness. -/
theorem common_tail : ∀ t : ℝ, 6 ≤ t →
    H1CircleAssembly.TotalPotential commonU t + t ≤ commonM := by
  intro t ht
  have h := tail_gap t ht
  have hpositive : (0 : ℝ) < 109/50 - 5/55296 := by norm_num
  linarith

/-- Fully unfolded witness form, for use with the common analytic assembly. -/
theorem exact_witness_tail : ∀ t : ℝ, 6 ≤ t →
    H1CircleAssembly.TotalPotential H1ActualPotential.comparisonPotential t + t ≤
      H1EnergyScalarBridge.offset - 157/100 := by
  simpa only [commonU, commonM] using common_tail

end
end KTheta.Obligation09
