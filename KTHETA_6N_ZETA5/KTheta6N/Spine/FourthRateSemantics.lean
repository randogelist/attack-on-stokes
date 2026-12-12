import KTheta6N.Spine.ThirdRateAffine
import KTheta6N.Spine.ThirdRateQuotient

/-!
# Actual profile from local floor and event geometry

The quotient integral is eliminated by the audited positive-x formula. The
remaining hypotheses are explicit local floor, event-direction and affine-cut
identities, together with a cut ordering; they are not a profile hypothesis.
This candidate does not assert that the certificate cells have those data.
External Lean compilation and axiom audit are required.
-/

namespace KTheta.FourthRateSemantics
noncomputable section

/-- A certified floor and an inequality on the fractional coordinate fix both
the actual event direction and its cut. -/
theorem low_event_of_floor (t : ℝ) (f : ℤ)
    (hf : (⌊t⌋ : ℤ) = f) (hlow : t-(f:ℝ) ≤ 1/2) :
    ActualDeficit.countDirection t = -1 ∧
      RateEventIntegral.eventCut t = t-(f:ℝ) := by
  have hfrac : ActualDeficit.fracCoord t = t-(f:ℝ) := by
    unfold ActualDeficit.fracCoord
    rw [hf]
  have hh : ActualDeficit.fracCoord t ≤ 1/2 := by rw [hfrac]; exact hlow
  constructor
  · unfold ActualDeficit.countDirection
    rw [if_pos hh]
  · unfold RateEventIntegral.eventCut
    rw [if_pos hh, hfrac]

/-- The complementary branch has the opposite direction and reflected cut. -/
theorem high_event_of_floor (t : ℝ) (f : ℤ)
    (hf : (⌊t⌋ : ℤ) = f) (hhigh : 1/2 < t-(f:ℝ)) :
    ActualDeficit.countDirection t = 1 ∧
      RateEventIntegral.eventCut t = 1-(t-(f:ℝ)) := by
  have hfrac : ActualDeficit.fracCoord t = t-(f:ℝ) := by
    unfold ActualDeficit.fracCoord
    rw [hf]
  have hh : ¬ ActualDeficit.fracCoord t ≤ 1/2 := by rw [hfrac]; linarith
  constructor
  · unfold ActualDeficit.countDirection
    rw [if_neg hh]
  · unfold RateEventIntegral.eventCut
    rw [if_neg hh, hfrac]

/-- Floor values determine the actual level and the zero-event offset. -/
theorem level_and_offset_of_floors (x : ℝ) (f₁ f₈ f₁₈ : ℤ)
    (h₁ : (⌊x⌋ : ℤ) = f₁) (h₈ : (⌊8*x⌋ : ℤ) = f₈)
    (h₁₈ : (⌊18*x⌋ : ℤ) = f₁₈) :
    NextProof.Rate.level x = f₁₈-1 ∧
      ActualDeficit.baseOffset x = (f₁₈-1)-5*(2*f₁+1)+(2*f₈+1) := by
  constructor
  · unfold NextProof.Rate.level
    rw [h₁₈]
  · unfold ActualDeficit.baseOffset NextProof.Rate.level
    rw [h₁, h₈, h₁₈]

/-- Exact pointwise profile from the four actual floor values and an affine
deficit. The quotient integral itself is no longer an input. -/
theorem profile_of_floors_and_deficit (x : ℝ) (hx : 0 < x)
    (f₁ f₈ f₁₈ : ℤ) (q : ℕ) (d₀ d₁ : ℝ)
    (h₁ : (⌊x⌋ : ℤ) = f₁) (h₈ : (⌊8*x⌋ : ℤ) = f₈)
    (h₁₈ : (⌊18*x⌋ : ℤ) = f₁₈) (hq : ⌊12*x⌋₊ = q)
    (hd : NextProof.Rate.deficitIntegral x = d₀+d₁*x) :
    NextProof.Rate.profile x =
      (12*(f₈:ℝ)-60*(f₁:ℝ)+6*((f₁₈-1:ℤ):ℝ)-24-12*(q:ℝ)-d₁) +
        (((q:ℝ)*((q:ℝ)+1)/2)-d₀)/x := by
  have hquot := ThirdRateQuotient.quotient_integral_formula x hx
  rw [hq] at hquot
  have hl : NextProof.Rate.level x = f₁₈-1 :=
    (level_and_offset_of_floors x f₁ f₈ f₁₈ h₁ h₈ h₁₈).1
  unfold NextProof.Rate.profile
  rw [h₁, h₈, hl, hquot, hd]
  field_simp [ne_of_gt hx] <;> ring

/-- Exact actual profile with the first event cut maximal. The cut identities
and their ordering are separate, directly checkable local statements. -/
theorem profile_of_first_cut_max (x : ℝ) (hx : 0 < x)
    (f₁ f₈ f₁₈ z a b : ℤ) (q : ℕ) (u₁ v₁ u₈ v₈ : ℝ)
    (h₁ : (⌊x⌋ : ℤ) = f₁) (h₈ : (⌊8*x⌋ : ℤ) = f₈)
    (h₁₈ : (⌊18*x⌋ : ℤ) = f₁₈) (hq : ⌊12*x⌋₊ = q)
    (hz : ActualDeficit.baseOffset x = z)
    (ha : -5*ActualDeficit.countDirection x = a)
    (hb : ActualDeficit.countDirection (8*x) = b)
    (hc₁ : RateEventIntegral.eventCut x = u₁+v₁*x)
    (hc₈ : RateEventIntegral.eventCut (8*x) = u₈+v₈*x)
    (hle : RateEventIntegral.eventCut (8*x) ≤ RateEventIntegral.eventCut x) :
    NextProof.Rate.profile x =
      (12*(f₈:ℝ)-60*(f₁:ℝ)+6*((f₁₈-1:ℤ):ℝ)-24-12*(q:ℝ)-
        ThirdRateAffine.slopeFirstMax z a b v₁ v₈) +
      (((q:ℝ)*((q:ℝ)+1)/2)-ThirdRateAffine.constantFirstMax z a b u₁ u₈)/x := by
  apply profile_of_floors_and_deficit x hx f₁ f₈ f₁₈ q _ _ h₁ h₈ h₁₈ hq
  exact ThirdRateAffine.deficit_affine_first_max x z a b u₁ v₁ u₈ v₈
    hz ha hb hc₁ hc₈ hle

/-- The matching formula with the second event cut maximal. -/
theorem profile_of_second_cut_max (x : ℝ) (hx : 0 < x)
    (f₁ f₈ f₁₈ z a b : ℤ) (q : ℕ) (u₁ v₁ u₈ v₈ : ℝ)
    (h₁ : (⌊x⌋ : ℤ) = f₁) (h₈ : (⌊8*x⌋ : ℤ) = f₈)
    (h₁₈ : (⌊18*x⌋ : ℤ) = f₁₈) (hq : ⌊12*x⌋₊ = q)
    (hz : ActualDeficit.baseOffset x = z)
    (ha : -5*ActualDeficit.countDirection x = a)
    (hb : ActualDeficit.countDirection (8*x) = b)
    (hc₁ : RateEventIntegral.eventCut x = u₁+v₁*x)
    (hc₈ : RateEventIntegral.eventCut (8*x) = u₈+v₈*x)
    (hle : RateEventIntegral.eventCut x ≤ RateEventIntegral.eventCut (8*x)) :
    NextProof.Rate.profile x =
      (12*(f₈:ℝ)-60*(f₁:ℝ)+6*((f₁₈-1:ℤ):ℝ)-24-12*(q:ℝ)-
        ThirdRateAffine.slopeSecondMax z a b v₁ v₈) +
      (((q:ℝ)*((q:ℝ)+1)/2)-ThirdRateAffine.constantSecondMax z a b u₁ u₈)/x := by
  apply profile_of_floors_and_deficit x hx f₁ f₈ f₁₈ q _ _ h₁ h₈ h₁₈ hq
  exact ThirdRateAffine.deficit_affine_second_max x z a b u₁ v₁ u₈ v₈
    hz ha hb hc₁ hc₈ hle

end
end KTheta.FourthRateSemantics
