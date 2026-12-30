import CollatzReciprocal20.Spine.OffsetTransport
import CollatzReciprocal20.Spine.Precision

/-!
Numerator coordinates for BXM (28). Multiplication by 2^t permutes
the three lifts of each class as a set over the corresponding scaled
base class. All lengths, including zero, use the same formula.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace CollatzRS20
open Finset CollatzAP

def offsetError (t h x : ℕ) : ℕ :=
  (3 * offsetCount t h x - threeLifts t h x) +
  (threeLifts t h x - 3 * offsetCount t h x)

def offsetVariation (t : ℕ) : ℕ :=
  ∑ h ∈ range (t+1), ∑ x ∈ range (stride h), offsetError t h x

/-- 3·2^t times the joint ℓ¹ norm on the left of (28), at exponent A. -/
def BXM28 (A : ℕ) : Prop :=
  ∃ C T : ℕ, ∀ t ≥ T, t ^ A * offsetVariation t ≤ C * (3 * 2^t)

private def cellError (t : ℕ) (u : ℕ × ℕ) : ℕ :=
  excess t u + (fullCount t u - 3 * restrictedCount t u)

private theorem cellError_zero (t : ℕ) (u : ℕ × ℕ) (hu : u ∉ supportAt t) :
    cellError t u = 0 := by
  have he : ((range (period t)).filter fun i => entry t i = u) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro i hi
    obtain ⟨hm,hv⟩ := mem_filter.mp hi
    exact hu (mem_image.mpr ⟨i,hm,hv⟩)
  simp [cellError, excess, restrictedCount, fullCount, he]

private theorem support_range {t h v : ℕ} (hu : (h,v) ∈ supportAt t) :
    h ≤ t ∧ v < stride h := by
  obtain ⟨i,_,he⟩ := mem_image.mp hu
  rw [entry, Prod.mk.injEq] at he
  rw [← he.1, ← he.2]
  exact ⟨oddCount_le _ _, Nat.mod_lt _ (stride_pos _)⟩

private theorem cell_sum (t : ℕ) :
    absoluteSum t = ∑ h ∈ range (t+1), ∑ v ∈ range (stride h), cellError t (h,v) := by
  have hsub : supportAt t ⊆ range (t+1) ×ˢ range (stride t) := by
    rintro ⟨h,v⟩ hu
    obtain ⟨hh,hv⟩ := support_range hu
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hh),
      mem_range.mpr (hv.trans_le (Nat.mul_le_mul_left 3
        (Nat.pow_le_pow_right (by decide : 0 < 3) hh)))⟩
  change (∑ u ∈ supportAt t, cellError t u) = _
  rw [sum_subset hsub (fun u _ hu => cellError_zero t u hu), sum_product]
  refine sum_congr rfl ?_
  intro h hh
  have hle : h ≤ t := Nat.le_of_lt_succ (mem_range.mp hh)
  have hs : range (stride h) ⊆ range (stride t) :=
    range_mono (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hle))
  symm
  refine sum_subset hs ?_
  intro v _ hv
  exact cellError_zero t (h,v) (fun he => hv (mem_range.mpr (support_range he).2))

/-- The measured histogram on a full period is exactly the word norm
with denominators cleared. The proof does not assume any mixing. -/
theorem absoluteSum_eq_offsetVariation (t : ℕ) :
    absoluteSum t = offsetVariation t := by
  rw [cell_sum, offsetVariation]
  refine sum_congr rfl ?_
  intro h _
  calc
    _ = ∑ v ∈ range (stride h), offsetError t h (coord t h v) := by
      refine sum_congr rfl ?_
      intro v hv
      unfold cellError excess offsetError
      rw [restrictedCount_offset _ _ _ (mem_range.mp hv),
          fullCount_offset _ _ _ (mem_range.mp hv)]
    _ = ∑ x ∈ (range (stride h)).image (coord t h), offsetError t h x := by
      rw [sum_image (coord_inj t h)]
    _ = _ := by rw [coord_image]

theorem offsetVariation_eq (t : ℕ) : offsetVariation t = 2 * discrepancy t :=
  (absoluteSum_eq_offsetVariation t).symm.trans (absoluteSum_eq t)

theorem bxm28_iff_period : BXM28 100011 ↔ PeriodMixing := by
  simp only [BXM28, PeriodMixing, absoluteSum_eq_offsetVariation, period]

theorem histogram_of_bxm28 (h : BXM28 100011) : HistogramBound :=
  histogram_of_fixed (fixed_of_period (bxm28_iff_period.mp h))

/-- The single dyadic comparison, expressed entirely in word coordinates. -/
theorem histogram_iff_offset :
    HistogramBound ↔ ∃ J : ℕ, ∀ j ≥ J,
      precision j * offsetVariation (depth j) ≤ 2 * 2 ^ depth j := by
  unfold HistogramBound
  have he (j : ℕ) :
      precision j * offsetVariation (depth j) = 2 * (precision j * discrepancy (depth j)) := by
    rw [offsetVariation_eq, mul_left_comm]
  constructor
  · rintro ⟨J,hJ⟩
    refine ⟨J, fun j hj => ?_⟩
    rw [he]
    exact Nat.mul_le_mul_left _ (hJ j hj)
  · rintro ⟨J,hJ⟩
    refine ⟨J, fun j hj => ?_⟩
    have hh := hJ j hj
    rw [he] at hh
    exact Nat.le_of_mul_le_mul_left hh (by decide)

end CollatzRS20
