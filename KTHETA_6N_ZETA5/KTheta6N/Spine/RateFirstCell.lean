import KTheta6N.Spine.RateEventFormula

/-!
# The first actual middle-rate profile cell

These candidate proofs specialize the audited exact event-integral formula to
1/3 ≤ x < 3/8. They identify all three floor inputs, the two event cuts and the
actual deficit integral on the complete cell. The quotient integral remains a
separate explicit input in the final profile formula; no global rate or
certificate identification is claimed. No local Lean execution.
-/

open Set
namespace KTheta.SecondRateFirstCell
noncomputable section

/-- The unit-scale floor is constant on the first actual profile cell. -/
theorem floor_one {x : ℝ} (hx : (1/3 : ℝ) ≤ x) (hx' : x < 3/8) :
    (⌊x⌋ : ℤ) = 0 := by
  apply Int.floor_eq_iff.mpr
  constructor <;> norm_num <;> linarith

/-- The eight-scale floor is constant on the first actual profile cell. -/
theorem floor_eight {x : ℝ} (hx : (1/3 : ℝ) ≤ x) (hx' : x < 3/8) :
    (⌊8*x⌋ : ℤ) = 2 := by
  apply Int.floor_eq_iff.mpr
  constructor <;> norm_num <;> linarith

/-- The frozen level is five throughout the first actual profile cell. -/
theorem level_eq_five {x : ℝ} (hx : (1/3 : ℝ) ≤ x) (hx' : x < 3/8) :
    NextProof.Rate.level x = 5 := by
  have hf : (⌊18*x⌋ : ℤ) = 6 := by
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num <;> linarith
  unfold NextProof.Rate.level
  rw [hf]
  norm_num

/-- The two fractions and event directions on the first profile cell. -/
theorem fractional_data {x : ℝ} (hx : (1/3 : ℝ) ≤ x) (hx' : x < 3/8) :
    ActualDeficit.fracCoord x = x ∧
      ActualDeficit.fracCoord (8*x) = 8*x-2 ∧
      ActualDeficit.countDirection x = -1 ∧
      ActualDeficit.countDirection (8*x) = 1 := by
  have hf1 := floor_one hx hx'
  have hf8 := floor_eight hx hx'
  have hfrac1 : ActualDeficit.fracCoord x = x := by
    simp only [ActualDeficit.fracCoord, hf1, Int.cast_zero, sub_zero]
  have hfrac8 : ActualDeficit.fracCoord (8*x) = 8*x-2 := by
    simp only [ActualDeficit.fracCoord, hf8, Int.cast_ofNat]
  have hlow : ActualDeficit.fracCoord x ≤ 1/2 := by rw [hfrac1]; linarith
  have hhigh : ¬ ActualDeficit.fracCoord (8*x) ≤ 1/2 := by rw [hfrac8]; linarith
  refine ⟨hfrac1, hfrac8, ?_, ?_⟩
  · simp only [ActualDeficit.countDirection, if_pos hlow]
  · simp only [ActualDeficit.countDirection, if_neg hhigh]

/-- The actual event cuts are affine, and the eight-scale cut is the smaller. -/
theorem event_cuts {x : ℝ} (hx : (1/3 : ℝ) ≤ x) (hx' : x < 3/8) :
    RateEventIntegral.eventCut x = x ∧
      RateEventIntegral.eventCut (8*x) = 3-8*x ∧
      RateEventIntegral.eventCut (8*x) ≤ RateEventIntegral.eventCut x := by
  obtain ⟨hf1, hf8, hd1, hd8⟩ := fractional_data hx hx'
  have hlow : ActualDeficit.fracCoord x ≤ 1/2 := by rw [hf1]; linarith
  have hhigh : ¬ ActualDeficit.fracCoord (8*x) ≤ 1/2 := by rw [hf8]; linarith
  have hc1 : RateEventIntegral.eventCut x = x := by
    unfold RateEventIntegral.eventCut
    rw [if_pos hlow, hf1]
  have hc8 : RateEventIntegral.eventCut (8*x) = 3-8*x := by
    unfold RateEventIntegral.eventCut
    rw [if_neg hhigh, hf8]
    ring
  refine ⟨hc1, hc8, ?_⟩
  rw [hc1, hc8]
  linarith

/-- The base offset is exactly five on the first cell. -/
theorem base_offset_eq_five {x : ℝ} (hx : (1/3 : ℝ) ≤ x) (hx' : x < 3/8) :
    ActualDeficit.baseOffset x = 5 := by
  simp only [ActualDeficit.baseOffset, level_eq_five hx hx',
    floor_one hx hx', floor_eight hx hx']
  norm_num

/-- The actual integral of the ordinary class deficit is nine throughout the
first cell, including its left endpoint. -/
theorem deficit_integral_eq_nine {x : ℝ} (hx : (1/3 : ℝ) ≤ x) (hx' : x < 3/8) :
    NextProof.Rate.deficitIntegral x = 9 := by
  obtain ⟨hf1, hf8, hd1, hd8⟩ := fractional_data hx hx'
  obtain ⟨hc1, hc8, hc8le⟩ := event_cuts hx hx'
  have hb := base_offset_eq_five hx hx'
  have h := RateEventIntegral.deficitIntegral_exact x
  dsimp only at h
  rw [hb, hd1, hd8, hc1, hc8, max_eq_left (by linarith : 3-8*x ≤ x)] at h
  norm_num [NextProof.Rate.progressionDeficit] at h
  linarith

/-- This is the exact actual profile up to its remaining quotient integral. -/
theorem profile_eq_first_cell {x : ℝ} (hx : (1/3 : ℝ) ≤ x) (hx' : x < 3/8) :
    NextProof.Rate.profile x = 30 - 2*NextProof.Rate.quotientIntegral x - 9/x := by
  unfold NextProof.Rate.profile
  rw [floor_one hx hx', floor_eight hx hx', level_eq_five hx hx',
    deficit_integral_eq_nine hx hx']
  norm_num <;> ring

/-- If the one remaining quotient-integral identity is supplied, the first
cell has exactly the affine-in-inverse-x shape used by the finite certificate. -/
theorem profile_eq_first_cell_of_quotient {x : ℝ}
    (hx : (1/3 : ℝ) ≤ x) (hx' : x < 3/8)
    (hquot : NextProof.Rate.quotientIntegral x = 24-5/x) :
    NextProof.Rate.profile x = -18+1/x := by
  rw [profile_eq_first_cell hx hx', hquot]
  ring

end
end KTheta.SecondRateFirstCell
