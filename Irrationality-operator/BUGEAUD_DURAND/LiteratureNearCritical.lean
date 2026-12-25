import BUGEAUD_DURAND.LiteratureRawBridge

/-! Explicit literature CX interface, not a Lean axiom.

Yubin He and Lingmin Liao, "Hausdorff dimension of tau-approximable
points on self-similar sets in R^d", arXiv:2608.15686v1 (16 Aug 2026).
In dimension one the theorem is valid for tau>1 sufficiently close
to 1. Substitution t=1+tau gives the external branch delta+2/t-1.
The theorem of the paper is recorded as a named Prop, not proved here.

https://arxiv.org/abs/2608.15686
https://arxiv.org/html/2608.15686v1

Only the middle t-range needs a new external arithmetic result after
the near-critical literature and native intrinsic branch are attached. -/
namespace BugeaudDurand.LiteratureNearCritical

open scoped ENNReal
open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.LiteratureRawBridge BugeaudDurand.LowerMerge
open BugeaudDurand.ArithmeticSchedule BugeaudDurand.IntrinsicMeasure

noncomputable section

def criticalExponent : ℝ := (2-δ)/(1-δ)

/-- The literal translated lower-dimensional conclusion of the paper.
The parameter epsilon is existential in the published statement. -/
def HeLiaoNearCritical (ε : ℝ) : Prop :=
  ∀ t : ℝ, 2 < t → t < 2+ε →
    ENNReal.ofReal (δ+2/t-1) ≤ dimH (rawCantorApproximation t)

def CX_HELIAO_NEARCRITICAL : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ HeLiaoNearCritical ε

theorem BD_external_dominates_iff (t : ℝ) (ht : 0 < t) :
    δ/t < δ+2/t-1 ↔ t < criticalExponent := by
  have hd : 0 < 1-δ := by linarith [BD_delta_pos_lt_one.2]
  have he : (δ+2/t-1)*t = 2-(1-δ)*t := by
    field_simp [ht.ne'] <;> ring
  unfold criticalExponent
  rw [div_lt_iff₀ ht,he,lt_div_iff₀ hd]
  constructor <;> intro h <;> linarith

theorem BD_critical_gt_two : 2 < criticalExponent := by
  have hd : 0 < 1-δ := by linarith [BD_delta_pos_lt_one.2]
  unfold criticalExponent
  rw [lt_div_iff₀ hd]
  linarith [BD_delta_pos_lt_one.1]

/-- The native intrinsic lower covers the entire large-t side. -/
theorem BD_partB_large_t (t : ℝ) (ht : 2 < t) (hc : criticalExponent ≤ t) :
    predictedDim t ≤ dimH (approximationSet t) := by
  unfold predictedDim
  have hn : ¬δ/t < δ+2/t-1 :=
    fun h => (not_lt_of_ge hc) ((BD_external_dominates_iff t (by linarith)).mp h)
  rw [max_eq_left (le_of_not_gt hn)]
  exact BD_intrinsic_dim_lower t (by linarith)

/-- Near-critical external literature conclusion, transported through
the raw-denominator normalization and rational-removal bridge. -/
theorem BD_partB_near_critical (ε : ℝ) (A : HeLiaoNearCritical ε)
    (t : ℝ) (ht : 2 < t) (hnear : t < 2+ε) :
    predictedDim t ≤ dimH (approximationSet t) := by
  unfold predictedDim
  by_cases h : δ/t ≤ δ+2/t-1
  · rw [max_eq_right h]
    exact (A t ht hnear).trans (BD_raw_dim_le_reduced t (by linarith))
  · rw [max_eq_left (le_of_not_ge h)]
    exact BD_intrinsic_dim_lower t (by linarith)

/-- The original arithmetic obligation, now only on the remaining
closed/open middle interval. No bound is postulated outside it. -/
def MiddleOccupancyArithmetic (ε : ℝ) : Prop :=
  ∀ t u : ℝ, 2+ε ≤ t → t < criticalExponent → 0 < u → u < δ+2/t-1 →
    ∃ K : ℝ, 0 ≤ K ∧ CofinalOccupancy t u K

theorem BD_external_middle (ε : ℝ) (A : MiddleOccupancyArithmetic ε)
    (t : ℝ) (ht : 2 < t) (hlo : 2+ε ≤ t) (hhi : t < criticalExponent) :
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
  obtain ⟨K,hK,hOcc⟩ := A t u hlo hhi hu0 hu
  exact BD_lower_from_cofinal_occupancy hOcc s hs hs1 hsu ht0 hK

/-- Part B reduced to the near-critical literature input plus one
explicit middle-interval arithmetic property. The latter is OPEN. -/
theorem BD_PART_B_FROM_HELIAO_AND_MIDDLE (ε : ℝ)
    (A : HeLiaoNearCritical ε) (B : MiddleOccupancyArithmetic ε) :
    ∀ t : ℝ, 2 < t → predictedDim t ≤ dimH (approximationSet t) := by
  intro t ht
  by_cases hc : criticalExponent ≤ t
  · exact BD_partB_large_t t ht hc
  by_cases hn : t < 2+ε
  · exact BD_partB_near_critical ε A t ht hn
  · have hhi : t < criticalExponent := lt_of_not_ge hc
    unfold predictedDim
    rw [max_eq_right ((BD_external_dominates_iff t (by linarith)).mpr hhi).le]
    exact BD_external_middle ε B t ht (le_of_not_gt hn) hhi

/-- A union of two literature/native covered ranges, without any
middle-range premise. -/
theorem BD_PART_B_COVERED_RANGES (ε : ℝ) (A : HeLiaoNearCritical ε) (t : ℝ)
    (ht : 2 < t) (h : t < 2+ε ∨ criticalExponent ≤ t) :
    predictedDim t ≤ dimH (approximationSet t) := by
  rcases h with hn | hc
  · exact BD_partB_near_critical ε A t ht hn
  · exact BD_partB_large_t t ht hc

#print axioms BD_external_dominates_iff
#print axioms BD_partB_large_t
#print axioms BD_partB_near_critical
#print axioms BD_PART_B_FROM_HELIAO_AND_MIDDLE
#print axioms BD_PART_B_COVERED_RANGES

end
end BugeaudDurand.LiteratureNearCritical
