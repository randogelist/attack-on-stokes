import CollatzDeltaOne.BitwiseVisits.Transfer
import CollatzDeltaOne.BitwiseVisits.Spine.Interval

/-! PreLean r1. The proof modules supplying the two external results
are IntervalSolution and R7Descent.Density.Main. -/
namespace CollatzDeltaOne.BitwiseVisits
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000

/-- A common ordinary density on all progressions, with the original
two strict floors and a stronger non-strict floor. -/
theorem main :
    ∃ δ : ℝ, AllProgressions δ ∧ HasDensity δ ∧ δ ≤ 1 ∧
      (3 : ℝ) / 2^38053 ≤ δ ∧
      (2097144939978432975608869 : ℝ) / 10^14244 < δ ∧
      (1 : ℝ) / 2^47237 < δ ∧
      (1048572469989216487804434 : ℝ) / 10^14244 < δ ∧
      (1 : ℝ) / 2^47238 < δ := by
  exact transfer interval_bound

/-- Both first-hit tests are retained, with a bound at every positive cutoff. -/
theorem fast :
    (∀ n : ℕ, 1 ≤ n → 3 * (n+1) ≤ 2^38053 * fastCount n) ∧
    (3 : ℝ) / 2^38053 ≤ liminf fastRatio atTop ∧
    (7268150511858032750856533 : ℝ) / 10^14245 < liminf fastRatio atTop ∧
    (1 : ℝ) / 2^47239 < liminf fastRatio atTop := by
  have hl : (3:ℝ) / 2^38053 ≤ liminf fastRatio atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      fast_liminf (K := 2^38053) (by decide +kernel) interval_bound
  have hq : intervalQuote.val ≤ liminf fastRatio atTop := intervalQuote_eq.trans_le hl
  have hp := Ratio.pos intervalQuote (by decide +kernel) (by decide +kernel)
  have hf := fast_lt_half.trans_le ((half_le_self hp.le).trans hq)
  refine ⟨fast_cutoffs, hl, ?_, fast_binary.trans hf⟩
  simpa only [fastQuote, Ratio.val, Nat.cast_pow, Nat.cast_ofNat] using hf

/-- The eventual-hit version needs no centered limit law. -/
theorem product {δ : ℝ} (ha : AllProgressions δ) :
    Tendsto ordinaryProduct atTop (𝓝 (defect δ)) ∧
    (Tendsto ordinaryProduct atTop (𝓝 0) ↔ δ = 1) ∧
    1 - δ ≤ (2^76106 / 9 : ℝ) * defect δ ∧
    (2^76106 / 9 : ℝ) * defect δ ≤ 2^94474 * defect δ := by
  have hd := inclusive ha
  have hl := interval_density_floor hd
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) hl
  have ht := ordinary_limit hd ha
  exact ⟨ht, zero_limit_iff hp ht, quantitative (upper ha) hl⟩

/-- Exact ordinary time floor(3 log n / log(4/3)). -/
theorem centered {δ : ℝ} (ha : AllProgressions δ) (h : CenteredLaw δ) :
    Tendsto (fun n : ℕ => (hits n : ℝ) / n) atTop (𝓝 (δ/2)) ∧
    fastQuote.val < liminf (fun n : ℕ => (hits n : ℝ) / n) atTop ∧
    Tendsto centeredProduct atTop (𝓝 (defect δ)) ∧
    (WX02 ↔ δ = 1) ∧ (WX02 ↔ Tendsto centeredProduct atTop (𝓝 0)) :=
  centered_of_bounds (upper ha) (interval_density_floor (inclusive ha)) h

end CollatzDeltaOne.BitwiseVisits
