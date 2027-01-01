import CollatzDeltaOne.AveragedPrefixes.Spine.Native
import CollatzDeltaOne.AveragedPrefixes.Spine.BandTail

/-!
AveragedPrefixes r2 for Lean 4.33.0.
The conclusion below is verbatim r1. The two remaining hypotheses are
visible in the type. The independent theorem `unconditional` is in Native.
-/
namespace CollatzDeltaOne.AveragedPrefixes
open Filter Topology
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem main (hbalance : OddBalance) (htail : BandTail (2^38053)) :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 ∧
    (3 : ℝ) / 2^38053 ≤ δ ∧
    (5684690861546113563420720 : ℝ) / 10^14243 < δ ∧
    (1 : ℝ) / 2^47232 < δ ∧
    (∀ n : ℕ, 1 ≤ n → 3*(n+1) ≤ 2^38053 * count n) ∧
    (∀ n : ℕ, 1 ≤ n → 3*n+2 ≤ 2^38053 * apCount 3 2 n) ∧
    Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) ∧
    Tendsto ordinaryDefect atTop (𝓝 (δ^2 * (1-δ))) ∧
    9 * (1-δ) ≤ (2 : ℝ)^76106 * (δ^2 * (1-δ)) ∧
    (0 ≤ 1-δ ∧ 1-δ ≤ (2 : ℝ)^94464 * (δ^2 * (1-δ))) ∧
    (δ^2 * (1-δ) = 0 ↔ δ = 1) ∧
    (Tendsto ordinaryDefect atTop (𝓝 0) ↔ δ = 1) := by
  obtain ⟨δ, hd, _, _⟩ := native_density
  exact ⟨δ, hd, (all_iff_odd_balance hd).mpr hbalance, of_interval (interval_of_tail htail) hd⟩

end CollatzDeltaOne.AveragedPrefixes
