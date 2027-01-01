import CollatzDeltaOne.StrongestBound.Unconditional.Transfer
import CollatzDeltaOne.PrimeTransfer.Prices.NarrowDensity

/-!
Independent Lean 4.33 target. This statement has the project's explicit
decimal bound and does not import the large interval tables.
-/
namespace CollatzDeltaOne.StrongestBound.Unconditional.Native
open Filter Topology
set_option autoImplicit false
set_option exponentiation.threshold 4000
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

private theorem positive {d : ℝ} {e : ℕ} (h : 1 / (10 : ℝ)^e < d) : 0 < d :=
  lt_trans (div_pos zero_lt_one (pow_pos (by norm_num : (0 : ℝ) < 10) e)) h

theorem main :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 ∧
      1 / (10:ℝ)^((10:ℕ)^59713633576152076177) < δ ∧
      CollatzDeltaOne.Positive.Windows.ChainBound.bound < CollatzDeltaOne.Positive.Windows.NarrowBound.bound ∧
      CollatzDeltaOne.Positive.Windows.NarrowBound.bound ≤ δ ∧
      Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) ∧
      Tendsto defect atTop (𝓝 (δ^2 * (1-δ))) ∧
      (Tendsto defect atTop (𝓝 0) ↔ δ = 1) := by
  obtain ⟨δ, hl, hu, ht⟩ := CollatzDeltaOne.Positive.Windows.NarrowBound.natural_density
  have hd : HasDensity δ := by
    simpa only [HasDensity, Project.count_eq_prefix] using ht
  exact ⟨δ, hd, progressions_of_density hd, hu, hl,
    CollatzDeltaOne.Positive.Windows.RampBound.gain.trans
      CollatzDeltaOne.Positive.Windows.NarrowBound.gain,
    CollatzDeltaOne.Positive.Windows.NarrowBound.lower ht,
    monks_limit hd, defect_limit hd, zero_iff_one hd (positive hl)⟩

#print axioms CollatzDeltaOne.StrongestBound.Unconditional.Native.main

end CollatzDeltaOne.StrongestBound.Unconditional.Native
