import BUGEAUD_DURAND.IntrinsicSupportPrelean
import BUGEAUD_DURAND.ArithmeticSchedulePrelean

/-! Merge the arithmetic external and native intrinsic branches.
Pass to the supremum of all strict lower exponents, rather than
assuming the endpoint itself is attained by a measure. Source-only. -/
namespace BugeaudDurand.LowerMerge

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.IntrinsicMeasure BugeaudDurand.IntrinsicSupport
open BugeaudDurand.ArithmeticSchedule

noncomputable section

/-- Exact order-continuity bridge without a separate endpoint assumption. -/
theorem BD_ofReal_le_of_intermediate (b : ℝ) (D : ENNReal)
    (h : ∀ s : ℝ, 0 < s → s < b → ENNReal.ofReal s ≤ D) :
    ENNReal.ofReal b ≤ D := by
  by_cases hb : 0 < b
  · by_contra hn
    have hlt : D < ENNReal.ofReal b := lt_of_not_ge hn
    have htop : D ≠ ⊤ := ne_top_of_lt hlt
    have hD : D.toReal < b := (ENNReal.ofReal_lt_ofReal_iff hb).mp
      (by rw [ENNReal.ofReal_toReal htop]; exact hlt)
    let s := (D.toReal+b)/2
    have hD0 : 0 ≤ D.toReal := ENNReal.toReal_nonneg
    have hs : 0 < s := by dsimp [s]; linarith
    have hsb : s < b := by dsimp [s]; linarith
    have hDs : D.toReal < s := by dsimp [s]; linarith
    have hDlt : D < ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_lt_ofReal_iff hs]
      exact hDs
    exact (not_le_of_gt hDlt) (h s hs hsb)
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hb)]
    exact zero_le

theorem BD_le_ofReal_of_intermediate (b : ℝ) (D : ENNReal)
    (h : ∀ s : ℝ, b < s → D ≤ ENNReal.ofReal s) :
    D ≤ ENNReal.ofReal b := by
  letI : NeBot (𝓝[Set.Ioi b] b) := nhdsWithin_Ioi_neBot le_rfl
  have hlim : Tendsto ENNReal.ofReal (𝓝[Set.Ioi b] b) (𝓝 (ENNReal.ofReal b)) :=
    ENNReal.continuous_ofReal.continuousAt.continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact h s hs

/-- Unconditional native intrinsic branch, including its endpoint by order. -/
theorem BD_intrinsic_dim_lower (t : ℝ) (ht : 1 < t) :
    ENNReal.ofReal (δ/t) ≤ dimH (approximationSet t) := by
  apply BD_ofReal_le_of_intermediate
  intro s hs hsb
  exact BD_intrinsic_lower t s ht hs hsb

/-- WX-B3 is needed only where the external branch strictly dominates
the intrinsic one. It is not assumed for redundant exponent ranges.
Each input is a cofinal finite integer occupancy estimate. -/
def ExternalOccupancyArithmetic : Prop :=
  ∀ t u : ℝ, 2 < t → δ/t < δ+2/t-1 →
    0 < u → u < δ+2/t-1 →
      ∃ K : ℝ, 0 ≤ K ∧ CofinalOccupancy t u K

theorem BD_external_dim_lower (A : ExternalOccupancyArithmetic)
    (t : ℝ) (ht : 2 < t) (hdom : δ/t < δ+2/t-1) :
    ENNReal.ofReal (δ+2/t-1) ≤ dimH (approximationSet t) := by
  apply BD_ofReal_le_of_intermediate
  intro s hs hsb
  let u := (s+(δ+2/t-1))/2
  have hsu : s < u := by dsimp [u]; linarith
  have hu : u < δ+2/t-1 := by dsimp [u]; linarith
  have hu0 := hs.trans hsu
  have ht0 : 0 < t := by linarith
  have h2 : (2:ℝ)/t < 1 := (div_lt_iff₀ ht0).mpr (by linarith)
  have hδ := BD_delta_pos_lt_one
  have hs1 : s ≤ 1 := by linarith
  obtain ⟨K,hK,hOcc⟩ := A t u ht hdom hu0 hu
  exact BD_lower_from_cofinal_occupancy hOcc s hs hs1 hsu ht0 hK

/-- This is exactly the lower inequality at the remote strict-exponent
receiver. No abstract dimension receiver is needed. -/
theorem BD_predicted_lower_from_occupancy (A : ExternalOccupancyArithmetic)
    (t : ℝ) (ht : 2 < t) :
    predictedDim t ≤ dimH (approximationSet t) := by
  unfold predictedDim
  by_cases h : δ/t < δ+2/t-1
  · rw [max_eq_right h.le]
    exact BD_external_dim_lower A t ht h
  · rw [max_eq_left (le_of_not_gt h)]
    exact BD_intrinsic_dim_lower t (by linarith)

#print axioms BD_ofReal_le_of_intermediate
#print axioms BD_intrinsic_dim_lower
#print axioms BD_predicted_lower_from_occupancy

end
end BugeaudDurand.LowerMerge
