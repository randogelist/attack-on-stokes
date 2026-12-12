import KTheta6N.Spine.MiddleEndpoints

/-!
# Rational evaluation of the included endpoint

At an exact half-integer the direction takes the lower branch. The
interaction term uses the larger of the two cuts, including equality.
All data on the rational side use only integer and rational operations.
-/

open KTheta

namespace KTheta6N.MiddleCell
noncomputable section

private def pointFracQ (l : ℚ) : ℚ := l - ((⌊l⌋ : ℤ) : ℚ)

private def pointDirQ (l : ℚ) : ℤ :=
  if pointFracQ l ≤ 1/2 then -1 else 1

private def pointCutQ (l : ℚ) : ℚ :=
  if pointFracQ l ≤ 1/2 then pointFracQ l else 1 - pointFracQ l

private def pointOffsetQ (l : ℚ) : ℤ :=
  ((⌊18*l⌋ : ℤ) - 1) - 5*(2*(⌊l⌋ : ℤ)+1) + (2*(⌊8*l⌋ : ℤ)+1)

private def pointDeficitQ (l : ℚ) : ℚ :=
  let z := pointOffsetQ l
  let a := -5 * pointDirQ l
  let b := pointDirQ (8*l)
  let c := pointCutQ l
  let d := pointCutQ (8*l)
  let v₀ : ℚ := NextProof.Rate.progressionDeficit z
  let v₁ : ℚ := NextProof.Rate.progressionDeficit (z+a)
  let v₂ : ℚ := NextProof.Rate.progressionDeficit (z+b)
  let v₃ : ℚ := NextProof.Rate.progressionDeficit (z+a+b)
  v₃/2 - (v₁-v₀)*c - (v₂-v₀)*d - (v₃-v₁-v₂+v₀)*max c d

/-- Rational version of the true endpoint value, independent of the
choice of affine model for the interior of the cell. -/
def pointQ (l : ℚ) : ℚ :=
  12*((⌊8*l⌋ : ℤ) : ℚ) - 60*((⌊l⌋ : ℤ) : ℚ) -
    2*(6*(⌊12*l⌋₊ : ℚ) - (⌊12*l⌋₊ : ℚ)*((⌊12*l⌋₊ : ℚ)+1)/(4*l)) +
    6*(((⌊18*l⌋ : ℤ)-1 : ℤ) : ℚ) - pointDeficitQ l/l - 24

private theorem pointFrac_cast (l : ℚ) :
    ActualDeficit.fracCoord (l : ℝ) = (pointFracQ l : ℝ) := by
  simp only [ActualDeficit.fracCoord, pointFracQ, Rat.floor_cast,
    Rat.cast_sub, Rat.cast_intCast]

private theorem pointLow_cast (l : ℚ) :
    ActualDeficit.fracCoord (l : ℝ) ≤ 1/2 ↔ pointFracQ l ≤ 1/2 := by
  have hh : ((1/2 : ℚ) : ℝ) = 1/2 := by
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  rw [pointFrac_cast, ← hh, Rat.cast_le]

private theorem pointDir_cast (l : ℚ) :
    ActualDeficit.countDirection (l : ℝ) = pointDirQ l := by
  unfold ActualDeficit.countDirection pointDirQ
  by_cases h : pointFracQ l ≤ 1/2
  · rw [if_pos ((pointLow_cast l).mpr h), if_pos h]
  · rw [if_neg (mt (pointLow_cast l).mp h), if_neg h]

private theorem pointCut_cast (l : ℚ) :
    RateEventIntegral.eventCut (l : ℝ) = (pointCutQ l : ℝ) := by
  unfold RateEventIntegral.eventCut pointCutQ
  by_cases h : pointFracQ l ≤ 1/2
  · rw [if_pos ((pointLow_cast l).mpr h), if_pos h, pointFrac_cast]
  · rw [if_neg (mt (pointLow_cast l).mp h), if_neg h, pointFrac_cast,
      Rat.cast_sub, Rat.cast_one]

private theorem floorEight_cast (l : ℚ) :
    (⌊8*(l : ℝ)⌋ : ℤ) = ⌊8*l⌋ := by
  simpa only [Rat.cast_mul, Rat.cast_ofNat] using
    (Rat.floor_cast (α := ℝ) (8*l))

private theorem floorEighteen_cast (l : ℚ) :
    (⌊18*(l : ℝ)⌋ : ℤ) = ⌊18*l⌋ := by
  simpa only [Rat.cast_mul, Rat.cast_ofNat] using
    (Rat.floor_cast (α := ℝ) (18*l))

private theorem floorTwelve_cast (l : ℚ) :
    ⌊12*(l : ℝ)⌋₊ = ⌊12*l⌋₊ := by
  have hf : (⌊12*(l : ℝ)⌋ : ℤ) = ⌊12*l⌋ := by
    simpa only [Rat.cast_mul, Rat.cast_ofNat] using
      (Rat.floor_cast (α := ℝ) (12*l))
  simpa only [Int.floor_toNat] using congrArg Int.toNat hf

private theorem pointOffset_cast (l : ℚ) :
    ActualDeficit.baseOffset (l : ℝ) = pointOffsetQ l := by
  simp only [ActualDeficit.baseOffset, NextProof.Rate.level, pointOffsetQ,
    floorEighteen_cast, floorEight_cast, Rat.floor_cast]

private theorem pointDeficit_cast (l : ℚ) :
    pointDeficit (l : ℝ) = (pointDeficitQ l : ℝ) := by
  have h₈ : ((8*l : ℚ) : ℝ) = 8*(l : ℝ) := by
    simp only [Rat.cast_mul, Rat.cast_ofNat]
  dsimp only [pointDeficit, pointDeficitQ, ThirdRateAffine.firstJump,
    ThirdRateAffine.secondJump, ThirdRateAffine.mixedJump,
    ThirdRateAffine.deficitValue]
  rw [← h₈]
  simp only [pointOffset_cast, pointDir_cast, pointCut_cast]
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_max]

/-- Every rational endpoint check can be transported without rounding. -/
theorem point_cast (l : ℚ) : pointValue (l : ℝ) = (pointQ l : ℝ) := by
  simp only [pointValue, pointQ, NextProof.Rate.level, pointDeficit_cast,
    floorEight_cast, floorTwelve_cast, floorEighteen_cast, Rat.floor_cast,
    Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat]

end
end KTheta6N.MiddleCell
