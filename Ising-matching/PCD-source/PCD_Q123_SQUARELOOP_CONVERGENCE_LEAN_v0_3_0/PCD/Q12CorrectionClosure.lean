import PCD.Q12Aggregate
import PCD.Q12ModelBounds
import PCD.Q3CorrectionClosure

namespace PCD

noncomputable section

open Filter Convergence
open scoped Topology

theorem pSquare12_eq_oddsLogistic (d q : ℕ) :
    pSquare12 d q = oddsLogistic (vB12 d q) (deltaSquare12 d q) := rfl

/-- A physical use requires an independently proved target identity and tail. -/
theorem q12_target_interval_of_identification_and_tail
    (d q : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    {target deltaTrue radius lower upper : ℝ}
    (hident : target = oddsLogistic (vB12 d q) deltaTrue)
    (htail : |deltaTrue - deltaSquare12 d q| ≤ radius)
    (hlower : lower ≤ pSquare12 d q) (hupper : pSquare12 d q ≤ upper) :
    lower - radius / 4 ≤ target ∧ target ≤ upper + radius / 4 := by
  rw [pSquare12_eq_oddsLogistic] at hlower hupper
  exact correction_interval_transfer (q12_vB_bounds d q hd3 hd11 hq1 hq2).1
    hident htail hlower hupper

/-- A correction budget sufficient to preserve the q=1,d=3 model rounding. -/
theorem q1_d3_rounds8_of_identification_and_tail
    {target deltaTrue : ℝ}
    (hident : target = oddsLogistic (vB12 3 1) deltaTrue)
    (htail : |deltaTrue - deltaSquare12 3 1| ≤ (1 : ℝ) / 100000000) :
    roundsTo8Real target 23029777 := by
  have hv : 0 < vB12 3 1 := by norm_num [vB12]
  have herr := correction_absolute_error_transfer hv hident htail
  rw [← pSquare12_eq_oddsLogistic 3 1] at herr
  rcases abs_le.mp herr with ⟨heL, heU⟩
  rcases q1_d3_enclosure with ⟨hL, hU⟩
  norm_num [rat] at hL hU
  unfold roundsTo8Real
  constructor <;> linarith

/-- The matching correction budget for the q=2,d=3 model rounding. -/
theorem q2_d3_rounds8_of_identification_and_tail
    {target deltaTrue : ℝ}
    (hident : target = oddsLogistic (vB12 3 2) deltaTrue)
    (htail : |deltaTrue - deltaSquare12 3 2| ≤ (1 : ℝ) / 100000000) :
    roundsTo8Real target 35358557 := by
  have hv : 0 < vB12 3 2 := by norm_num [vB12]
  have herr := correction_absolute_error_transfer hv hident htail
  rw [← pSquare12_eq_oddsLogistic 3 2] at herr
  rcases abs_le.mp herr with ⟨heL, heU⟩
  rcases q2_d3_enclosure with ⟨hL, hU⟩
  norm_num [rat] at hL hU
  unfold roundsTo8Real
  constructor <;> linarith

/-- A convergent correction sequence tends to its independently identified target. -/
theorem q12_correction_convergence_of_identification
    (d q : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    {target deltaTrue : ℝ} {delta : ℕ → ℝ}
    (hident : target = oddsLogistic (vB12 d q) deltaTrue)
    (hdelta : Tendsto delta atTop (𝓝 deltaTrue)) :
    Tendsto (fun n => oddsLogistic (vB12 d q) (delta n)) atTop (𝓝 target) := by
  exact identified_target_tendsto
    (q12_vB_bounds d q hd3 hd11 hq1 hq2).1 hident hdelta

/-- Target identification and the actual vanishing correction tail remain inputs. -/
theorem q12_target_converges_of_identification_and_vanishing_tail
    (d q : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    {target deltaTrue : ℝ} {delta radius : ℕ → ℝ}
    (hident : target = oddsLogistic (vB12 d q) deltaTrue)
    (htail : ∀ n, |deltaTrue - delta n| ≤ radius n)
    (hradius : Tendsto radius atTop (𝓝 0)) :
    Tendsto (fun n => oddsLogistic (vB12 d q) (delta n)) atTop (𝓝 target) := by
  exact q12_correction_convergence_of_identification d q hd3 hd11 hq1 hq2 hident
    (correction_tendsto_of_vanishing_tail htail hradius)

end
end PCD
