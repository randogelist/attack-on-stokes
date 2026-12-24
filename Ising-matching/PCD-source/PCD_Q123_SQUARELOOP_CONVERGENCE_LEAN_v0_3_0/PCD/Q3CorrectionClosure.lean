import PCD.Q3Aggregate
import PCD.Q3ModelBounds
import PCD.CorrectionTransfer

namespace PCD

noncomputable section

open Filter Convergence
open scoped Topology

theorem pSquare_eq_oddsLogistic (d : ℕ) :
    pSquare d = oddsLogistic (vB d) (deltaSquare d) := rfl

/-- A physical use of this theorem requires an independently proved target identity. -/
theorem q3_target_interval_of_identification_and_tail
    (d : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    {target deltaTrue radius lower upper : ℝ}
    (hident : target = oddsLogistic (vB d) deltaTrue)
    (htail : |deltaTrue - deltaSquare d| ≤ radius)
    (hlower : lower ≤ pSquare d) (hupper : pSquare d ≤ upper) :
    lower - radius / 4 ≤ target ∧ target ≤ upper + radius / 4 := by
  rw [pSquare_eq_oddsLogistic] at hlower hupper
  exact correction_interval_transfer (q3_vB_bounds d hd3 hd11).1
    hident htail hlower hupper

/-- A concrete sufficient correction budget for preserving the d=3 rounding cell. -/
theorem q3_d3_rounds8_of_identification_and_tail
    {target deltaTrue : ℝ}
    (hident : target = oddsLogistic (vB 3) deltaTrue)
    (htail : |deltaTrue - deltaSquare 3| ≤ (1 : ℝ) / 100000000) :
    roundsTo8Real target 42473310 := by
  have hv : 0 < vB 3 := (q3_vB_bounds 3 (by norm_num) (by norm_num)).1
  have herr := correction_absolute_error_transfer hv hident htail
  rw [← pSquare_eq_oddsLogistic 3] at herr
  rcases abs_le.mp herr with ⟨heL, heU⟩
  rcases q3_d3_enclosure with ⟨hL, hU⟩
  norm_num [rat] at hL hU
  unfold roundsTo8Real
  constructor <;> linarith

/-- A correction hierarchy converges to its independently identified target. -/
theorem q3_correction_convergence_of_identification
    (d : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    {target deltaTrue : ℝ} {delta : ℕ → ℝ}
    (hident : target = oddsLogistic (vB d) deltaTrue)
    (hdelta : Tendsto delta atTop (𝓝 deltaTrue)) :
    Tendsto (fun n => oddsLogistic (vB d) (delta n)) atTop (𝓝 target) := by
  exact identified_target_tendsto (q3_vB_bounds d hd3 hd11).1 hident hdelta

/-- A vanishing remainder implies convergence of the correction hierarchy. -/
theorem correction_tendsto_of_vanishing_tail
    {deltaTrue : ℝ} {delta radius : ℕ → ℝ}
    (htail : ∀ n, |deltaTrue - delta n| ≤ radius n)
    (hradius : Tendsto radius atTop (𝓝 0)) :
    Tendsto delta atTop (𝓝 deltaTrue) := by
  have hc : Tendsto (fun _ : ℕ => deltaTrue) atTop (𝓝 deltaTrue) :=
    tendsto_const_nhds
  have hlow : Tendsto (fun n => deltaTrue - radius n) atTop (𝓝 deltaTrue) := by
    simpa using hc.sub hradius
  have hupp : Tendsto (fun n => deltaTrue + radius n) atTop (𝓝 deltaTrue) := by
    simpa using hc.add hradius
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp
  · intro n
    have h := (abs_le.mp (htail n)).2
    linarith
  · intro n
    have h := (abs_le.mp (htail n)).1
    linarith

/-- Physical use requires both an independent identity and an actual vanishing tail. -/
theorem q3_target_converges_of_identification_and_vanishing_tail
    (d : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    {target deltaTrue : ℝ} {delta radius : ℕ → ℝ}
    (hident : target = oddsLogistic (vB d) deltaTrue)
    (htail : ∀ n, |deltaTrue - delta n| ≤ radius n)
    (hradius : Tendsto radius atTop (𝓝 0)) :
    Tendsto (fun n => oddsLogistic (vB d) (delta n)) atTop (𝓝 target) := by
  exact q3_correction_convergence_of_identification d hd3 hd11 hident
    (correction_tendsto_of_vanishing_tail htail hradius)

end
end PCD
