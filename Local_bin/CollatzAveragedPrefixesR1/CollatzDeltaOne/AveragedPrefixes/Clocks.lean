import CollatzDeltaOne.AveragedPrefixes.Core
import CollatzDeltaOne.AveragedPrefixes.Spine.Centered
import CollatzDeltaOne.AveragedPrefixes.Spine.HarvestShell

/-!
Two independent implications for the earlier deadlines of r5.
Neither implication is an input to AveragedPrefixes.main.
-/
namespace CollatzDeltaOne.AveragedPrefixes
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

/-- Under the fixed-shift law both actual proportions have limits.
The factor 4 in the centered product recovers the unrestricted defect. -/
theorem centered {δ : ℝ} (hi : IntervalBound (2^38053)) (hd : HasDensity δ)
    (hl : CenteredLaw δ) :
    Tendsto fastRatio atTop (𝓝 (δ/2)) ∧
    Tendsto earlyRatio atTop (𝓝 (δ/2)) ∧
    (1 : ℝ) / 2^47233 < δ/2 ∧
    Tendsto centeredDefect atTop (𝓝 (δ^2 * (1-δ))) ∧
    (Tendsto centeredDefect atTop (𝓝 0) ↔ δ = 1) := by
  obtain ⟨hu, hf, _, hb, _⟩ := of_interval hi hd
  have hr := centered_limit hl
  have ht : Tendsto centeredDefect atTop (𝓝 (δ^2 * (1-δ))) :=
    centered_defect_tendsto hu hr
  have he := defect_zero_iff (defect_floor_mul hf) hu
  refine ⟨fast_limit hl, hr, ?_, ht, zero_limit_iff ht he⟩
  rw [show (47233 : ℕ) = 47232 + 1 by decide, pow_succ, ← div_div]
  exact div_lt_div_of_pos_right hb (by norm_num)

/-- A finite cross-product for the weighted shell in HarvestTransfer (7),(8).
It does not provide any trajectories. -/
theorem harvest_mass_comparison :
    106 * (3 * 10^11442 : ℕ) <
    100 * 2^(37796+55) * 383337580196121986264023 * 4327290802576734658770488 := by
  decide +kernel

/-- The only trajectory input to this implication is HarvestShell.
The input is independent of both density laws. -/
theorem from_shell (h : HarvestShell clock) :
    (∀ᶠ n : ℕ in atTop, n ≤ 2^47137 * (earlySet clock n).card ∧
                         n ≤ 2^47137 * (earlyAP clock n).card) ∧
    (1 : ℝ)/2^47137 ≤ liminf fastRatio atTop ∧
    (1 : ℝ)/2^47137 ≤ liminf earlyRatio atTop ∧
    (1970163721517787519927292 : ℝ)/10^14243 < liminf fastRatio atTop ∧
    (1970163721517787519927292 : ℝ)/10^14243 < liminf earlyRatio atTop ∧
    (1 : ℝ)/2^47234 < liminf fastRatio atTop ∧
    (1 : ℝ)/2^47234 < liminf earlyRatio atTop := by
  have ho := harvest_to_oldOdd h
  obtain ⟨ha,hb⟩ := early_liminf clock_pos clock_gain_lower ho
  have fa := fast_comparison.2.trans_le ha
  have fb := fast_comparison.2.trans_le hb
  exact ⟨early_eventually clock_pos clock_gain_lower ho, ha, hb, fa, fb,
    fast_comparison.1.trans fa, fast_comparison.1.trans fb⟩

end CollatzDeltaOne.AveragedPrefixes
