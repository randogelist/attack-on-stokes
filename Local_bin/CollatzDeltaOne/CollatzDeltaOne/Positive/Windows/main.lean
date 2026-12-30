import CollatzDeltaOne.Positive.Windows.Shorter
import CollatzDeltaOne.Positive.Windows.Spectrum

/-!
The proposed small window theorem is conditional on the estimates
in PersistenceInputs and the path expansion in WindowInputs.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000

def addedDepth : ℕ := 358000 * 3^150000
def proposed : ℝ := windowFloor 179000 150000 addedDepth

theorem floor_comparison : 1 / (2:ℝ)^addedDepth < proposed :=
  simple_lt_floor 179000 150000 addedDepth (by decide)

/-- Section 6, after the two analytic inputs. The bound on a product of
179000 coefficients at exponent 5.4 costs 966600 ternary digits. -/
theorem of_estimates
    (ha : PersistenceInputs 3000000 1546000)
    (hw : WindowInputs 1546000 179000 150000 addedDepth 966600) :
    ∃ δ : ℝ, proposed ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  density_of_inputs (by decide) (tail_small 773000 179000 966600 (by decide)) ha hw

theorem simple_of_estimates
    (ha : PersistenceInputs 3000000 1546000)
    (hw : WindowInputs 1546000 179000 150000 addedDepth 966600) :
    ∃ δ : ℝ, 1 / (2:ℝ)^addedDepth < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ, hl, hu, ht⟩ := of_estimates ha hw
  exact ⟨δ, floor_comparison.trans_le hl, hu, ht⟩

/-- A single spectral estimate on the centered counts suffices for
all persistence functions. Parseval and the payoff identity are proved. -/
theorem of_spectrum
    (ha : PersistenceInputs 3000000 1546000)
    (hw : Spectrum 1546000 179000 150000 addedDepth 966600) :
    ∃ δ : ℝ, proposed ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  density_of_spectrum (by decide) (tail_small 773000 179000 966600 (by decide)) ha hw

/-- Unconditional native target, separate from the window reduction. -/
theorem main : 0 < Shorter.bound ∧
    ∃ δ : ℝ, Shorter.bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  Shorter.density

#print axioms Checked.histogram
#print axioms Checked.fourth_budget
#print axioms CollatzDeltaOne.Positive.Windows.main
#print axioms Checked.decimal
#print axioms Band.attenuation
#print axioms Shorter.sixth_budget
#print axioms Shorter.decimal
#print axioms projection
#print axioms persistence
#print axioms weighted_payoff
#print axioms normalized_parseval
#print axioms centered_sum
#print axioms of_spectrum
#print axioms of_estimates
#print axioms simple_of_estimates

end CollatzDeltaOne.Positive.Windows
end
