import CollatzMonks.CriticalResidue.main
import CollatzMonks.CriticalResidue.R14.Spine.Odd
import CollatzMonks.CriticalResidue.R14.Spine.Prefix
import CollatzMonks.CriticalResidue.R14.Spine.Limits

/-! Additive Lean 4.33.0 candidate for CriticalResidue r14.
The full r13 conclusion, the density floor and the endpoint at 1 are
separate statements. None of the three infinite tests is postulated. -/
namespace CollatzMonks.CriticalResidue.R14
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

/-- Retain all fields of the r13 conclusion, using its own finite field
as the input in place of the fast open-interval estimate. -/
theorem of_cutoffs {δ : ℝ} (h : NativeConclusion δ) (hc : Cutoffs (2^38053)) :
    Conclusion δ := by
  have hk : 0 < (2:ℕ)^38053 := by decide +kernel
  have hl : intervalFloor ≤ δ := by
    simpa only [intervalFloor, Nat.cast_pow, Nat.cast_ofNat] using
      floor_of_cutoffs hk hc h.density
  obtain ⟨hb, ha, he, hf⟩ := published_floors hl
  exact ⟨h.density, h.upper, hl, strict_dyadic.trans_le hl, hb, ha, he, hf,
    hc, h.progression, h.attained, h.exactMinimum, h.ordinary, h.centered,
    comparison12 hl h.upper, comparison_strong hl h.upper, h.zero, h.vanishing⟩

theorem conclusion_iff_tail : (∃ δ : ℝ, Conclusion δ) ↔ Tail := by
  constructor
  · rintro ⟨δ, h⟩
    exact cutoffs_iff_tail.mp h.finite
  · intro ht
    obtain ⟨δ, h⟩ := native_result
    exact ⟨δ, of_cutoffs h (cutoffs_iff_tail.mpr ht)⟩

/-- Only one finite witness per precision is necessary and sufficient
for the sharp numerical bound on the natural density. -/
theorem density_iff_lane :
    (∃ δ : ℝ, HasDensity δ ∧ (3:ℝ)/2^38053 ≤ δ) ↔ LaneTest 3 (2^38053) := by
  constructor
  · rintro ⟨δ, hd, hl⟩
    exact (sharp_iff hd).mpr hl
  · intro ht
    obtain ⟨δ, h⟩ := native_result
    exact ⟨δ, h.density, (sharp_iff h.density).mp ht⟩

theorem tail_implies_lane (ht : Tail) : LaneTest 3 (2^38053) := by
  obtain ⟨δ, h⟩ := conclusion_iff_tail.mpr ht
  exact density_iff_lane.mp ⟨δ, h.density, h.quantitative⟩

/-- Exact reduction of the full r13 conclusion including all progressions. -/
theorem main :
    (∃ δ : ℝ, Conclusion δ ∧ AllProgressions δ) ↔
      Tail ∧ (∃ d : ℝ, OddProgressions d) := by
  constructor
  · rintro ⟨δ, h, ha⟩
    exact ⟨cutoffs_iff_tail.mp h.finite, δ, (all_iff_odd δ).mp ha⟩
  · rintro ⟨ht, d, ho⟩
    obtain ⟨δ, h⟩ := conclusion_iff_tail.mpr ht
    have ha := (all_iff_odd d).mpr ho
    have he : δ = d := tendsto_nhds_unique h.progression (ha 3 2 (by decide))
    exact ⟨δ, h, he.symm ▸ ha⟩

#print axioms reduce_to_odd
#print axioms all_iff_odd
#print axioms cutoffs_iff_samples
#print axioms dyadic_hits
#print axioms timed_prefix
#print axioms finite_prefix
#print axioms dyadic_prefix
#print axioms cutoffs_iff_tail
#print axioms conclusion_iff_tail
#print axioms lane_iff
#print axioms density_iff_lane
#print axioms tail_implies_lane
#print axioms one_iff_collatz
#print axioms sparse_iff_collatz
#print axioms main
end
end CollatzMonks.CriticalResidue.R14
