import CollatzDeltaOne.Positive.Windows.Staged

/-! The exact integer cutoff for the sixth-power tail budget gives a
smaller median rank than the power-of-two estimate. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Refined
open CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def cutoff : ℕ :=
  369213486801262911761629765840566929584568981671580936215757974025968768323154502869097762409553419881531830225321415744217

def start : ℕ := 100 * cutoff
def bound : ℝ := floorAt (TowardOne.Median.rank start)
def price : ℝ := Rate.constant * Staged.total + Rate.constant * geom 8 (99/100)

/-- Both sides of the integer cutoff for the sixth-power estimate. -/
theorem tight :
    price ≤ 25 * (cutoff:ℝ)^6 ∧ 25 * ((cutoff:ℝ)-1)^6 < price := by
  norm_num [cutoff, price, Staged.total, Rate.constant, geom,
    ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

theorem density : 0 < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha, he⟩ := Staged.histogram
  obtain ⟨hb, hg⟩ := geom_bound 8 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  exact ⟨floorAt_pos _, Staged.from_sixth (D := cutoff) (by decide) (by decide)
    ha hb he hg tight.1⟩

theorem digits_le : TowardOne.Median.rank start ≤ 2*10^124 := by decide

theorem decimal :
    ∃ δ : ℝ, Checked.decimalFloor 124 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  Checked.decimal_of_digits 124 (TowardOne.Median.rank start) digits_le density.2

#print axioms tight
#print axioms decimal

end CollatzDeltaOne.Positive.Windows.Refined
end
