import CollatzMonks.CriticalResidue.Spine.Amplification
import CollatzMonks.CriticalResidue.Spine.Floors
import CollatzMonks.CriticalResidue.Spine.Centered

namespace CollatzMonks.CriticalResidue
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000

/-! The numerical implication and product reduction use only Mathlib. -/

/-- Arithmetic, the exact finite minimum and the two forms of the product. -/
structure Conclusion (δ : ℝ) : Prop where
  density : HasDensity δ
  upper : δ ≤ 1
  quantitative : (3 : ℝ) / 2^38053 ≤ δ
  strictDyadic : (1 : ℝ) / 2^38052 < δ
  binary12 : (1 : ℝ) / 2^47401 < floor12
  decimal12 : floor12 < δ
  binaryOrdinary : (1 : ℝ) / 2^47402 < ordinary12
  decimalOrdinary : ordinary12 < δ
  finite : ∀ n : ℕ, 1 ≤ n → 3 * (n+1) ≤ 2^38053 * count n
  progression : Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ)
  attained : ∀ n, IsLeast (Set.range (J n)) (leastMiss n)
  exactMinimum : ∀ n, leastMiss n = n + count n - count (2*n)
  ordinary : Tendsto ordinaryProduct atTop (𝓝 (product δ))
  centered : CenteredPrefix δ → Tendsto centeredProduct atTop (𝓝 (product δ))
  bound12 : product δ ≤ 1-δ ∧ 1-δ ≤ product δ / floor12^2 ∧
    product δ / floor12^2 ≤ 2^94802 * product δ
  stronger : product δ ≤ 1-δ ∧ 1-δ ≤ product δ / intervalFloor^2 ∧
    product δ / intervalFloor^2 ≤ 2^76103 * product δ
  zero : product δ = 0 ↔ δ = 1
  vanishing : Tendsto ordinaryProduct atTop (𝓝 0) ↔ δ = 1

/-- All inputs are named, including the original open-interval count. -/
theorem transfer {δ : ℝ} (hd : HasDensity δ) (hu : δ ≤ 1)
    (hi : IntervalBound (2^38053)) : Conclusion δ := by
  have hk : 9 ≤ (2:ℕ)^38053 := by decide +kernel
  have hl : intervalFloor ≤ δ := by
    simpa only [intervalFloor, Nat.cast_pow, Nat.cast_ofNat] using density_floor hk hi hd
  obtain ⟨hb, ha, he, hf⟩ := published_floors hl
  have ho := ordinary_limit hd
  have hz := root_iff hl
  refine ⟨hd, hu, hl, strict_dyadic.trans_le hl, hb, ha, he, hf, finite_all hk hi, lane32 hd,
    minimum_attained, leastMiss_eq, ho, centered_limit hu, comparison12 hl hu,
    comparison_strong hl hu, hz, ?_⟩
  constructor
  · intro h
    exact hz.mp (tendsto_nhds_unique ho h)
  · intro h
    rw [hz.mpr h] at ho
    exact ho

end
end CollatzMonks.CriticalResidue
