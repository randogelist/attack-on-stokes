import QQRH_PartB.Spine.Enclosure

/-! The series for log p and the geometric majorant of its omitted terms. -/

namespace QQRHPrimeRootArithmetic.PartB.Enclosure
noncomputable section

open Filter
open scoped Topology

private def logRatio (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) + 1)

private def logSummand (z : ℝ) (i : ℕ) : ℝ :=
  2 * (z ^ (2 * i + 1) / (2 * (i : ℝ) + 1))

private theorem logSeries (p : ℕ) (hp : 2 ≤ p) :
    HasSum (logSummand (logRatio p)) (Real.log p) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hs := Real.hasSum_log_one_add (show 0 ≤ (p : ℝ) - 1 by linarith)
  rw [show 1 + ((p : ℝ) - 1) = p by ring,
      show (p : ℝ) - 1 + 2 = (p : ℝ) + 1 by ring] at hs
  convert! hs using 1
  funext i
  simp only [logSummand, logRatio, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  ring

private theorem logLower (p l : ℕ) :
    ((logBounds l p).lo : ℝ) =
      ∑ i ∈ Finset.range l, logSummand (logRatio p) i := by
  simp only [logBounds, logSummand, logRatio]
  push_cast
  rw [Finset.mul_sum]

private theorem logUpper (p l : ℕ) :
    ((logBounds l p).hi : ℝ) =
      (∑ i ∈ Finset.range l, logSummand (logRatio p) i) +
        logSummand (logRatio p) l * (1 - (logRatio p) ^ 2)⁻¹ := by
  simp only [logBounds, logSummand, logRatio]
  push_cast
  rw [Finset.mul_sum]
  -- The omitted tail has a product in its denominator.
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem logTailTerm (z : ℝ) (hz : 0 ≤ z) (l i : ℕ) :
    logSummand z (i + l) ≤ logSummand z l * (z ^ 2) ^ i := by
  unfold logSummand
  rw [show 2 * (i + l) + 1 = (2 * l + 1) + 2 * i by omega, pow_add, pow_mul]
  push_cast
  calc
    _ ≤ 2 * (z ^ (2 * l + 1) * (z ^ 2) ^ i / (2 * (l : ℝ) + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      linarith [Nat.cast_nonneg (α := ℝ) i]
    _ = _ := by ring

theorem logTracks (p : ℕ) (hp : 2 ≤ p) :
    Tracks (fun l => some (logBounds l p)) (Real.log p) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hz : 0 ≤ logRatio p := by
    unfold logRatio
    exact div_nonneg (by linarith) (by positivity)
  have hz' : logRatio p < 1 := by
    unfold logRatio
    rw [div_lt_one (show 0 < (p : ℝ) + 1 by positivity)]
    linarith
  have hs := logSeries p hp
  constructor
  · intro l _ a ha
    obtain rfl := Option.some.inj ha
    unfold Encloses
    rw [logLower, logUpper]
    constructor
    · refine sum_le_hasSum _ ?_ hs
      intro i _
      unfold logSummand
      positivity
    · have hq : (logRatio p) ^ 2 < 1 := by
        rw [sq]
        exact (mul_le_of_le_one_left hz hz'.le).trans_lt hz'
      have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg _) hq).mul_left
        (logSummand (logRatio p) l)
      have htail := (hasSum_nat_add_iff' l).mpr hs
      have hbound := hasSum_le (logTailTerm _ hz l) htail hgeom
      exact sub_le_iff_le_add'.mp hbound
  · refine ⟨fun l => logBounds l p, Eventually.of_forall (fun _ => rfl), ?_, ?_⟩
    · simp only [logLower]
      exact hs.tendsto_sum_nat
    · simp only [logUpper]
      simpa only [zero_mul, add_zero] using
        hs.tendsto_sum_nat.add
          (hs.summable.tendsto_atTop_zero.mul_const (1 - (logRatio p) ^ 2)⁻¹)

end
end QQRHPrimeRootArithmetic.PartB.Enclosure
