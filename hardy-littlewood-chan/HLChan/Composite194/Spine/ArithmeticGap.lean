import HLChan.Composite194.Spine.CompositeCrossing
import HLChan.Composite194.Spine.Comparison
import HLChan.Composite194.Spine.RationalSample

/-!
Compare two rational rows on precisely the same admissible cells.
The comparison error is taken before squaring. Its integer test is
equivalent, at each order, to control of the original signed discrepancy.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

def gapValues (k : ℕ) : CellValues := fun t B z =>
  compositeValues k t B z - ratSample k t B z

def GapAt (k : ℕ) : Prop := QuotientBound k (cellEnergy k (gapValues k))

variable {k : ℕ}

theorem rational_sample_transfer (k : ℕ) :
    GridAt k (diff (sample k) (extendQ k (ratSample k))) := by
  refine grid_of_pointwise (D := 1) zero_lt_one ?_
  intro ε he
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with t ht
  intro B _ _ s _
  rw [one_mul]
  unfold diff sample extendQ
  by_cases hm : s ∈ (tickets k t B).image (pack t)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    rw [embedded_pack hw, spread_pack _ hw]
    have h := ratSample_error (k := k) (B := B) ht w.1
    rw [abs_sub_comm] at h
    refine le_trans ?_ (one_le_length ht he)
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  · rw [embedded_outside hm, spread_outside _ hm, Int.cast_zero, mul_zero,
      sub_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem extend_gap (k : ℕ) : extendQ k (gapValues k) =
    diff (extendQ k (compositeValues k)) (extendQ k (ratSample k)) := by
  funext t B s
  unfold diff extendQ spread gapValues
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro w _
  by_cases h : pack t w = s <;> simp only [h, if_true, if_false, Rat.cast_sub, sub_zero]

theorem gap_transfer (hk : 2 ≤ k) :
    GridAt k (diff (discrepancy k) (extendQ k (gapValues k))) := by
  rw [extend_gap]
  have h := grid_sub (composite_transfer hk) (rational_sample_transfer k)
  have he : diff (discrepancy k)
      (diff (extendQ k (compositeValues k)) (extendQ k (ratSample k))) =
      diff (diff squareRaw (extendQ k (compositeValues k)))
        (diff (sample k) (extendQ k (ratSample k))) := by
    funext t B s
    unfold diff discrepancy
    ring
  rw [he]
  exact h

theorem gap_iff_discrepancy (hk : 2 ≤ k) :
    GapAt k ↔ GridAt k (discrepancy k) :=
  (cell_quotient hk (gapValues k)).trans (grid_iff_of_diff (gap_transfer hk)).symm

theorem rational_sample_iff_194 (hk : 2 ≤ k) :
    QuotientBound k (cellEnergy k (ratSample k)) ↔
      IntegerBound (numerator k) (denominator k) :=
  (cell_quotient hk (ratSample k)).trans
    ((grid_iff_of_diff (rational_sample_transfer k)).symm.trans (order_iff_grid hk).symm)

theorem composite_iff_194_of_gap (hk : 2 ≤ k) (hd : GapAt k) :
    CompositeAt k ↔ IntegerBound (numerator k) (denominator k) :=
  (composite_iff_chan_order hk).trans
    (order_iff_chan hk ((gap_iff_discrepancy hk).mp hd)).symm

end MasterPackage.HardyLittlewood.Composite194
