import KTheta6N.Spine.RateEventFormula

/-!
# An affine-cell reduction for the actual middle-prime profile

The exact event formula from `RateEventIntegral` is first rearranged without
any cell assumptions.  The subsequent lemmas turn explicit direction and
cut identities into an affine deficit.  They do not assert those identities
on the full certificate partition, establish the certificate margin, or
close the global middle-rate obligation.  This is a candidate for external
Lean compilation and audit; no local Lean execution.
-/

namespace KTheta.ThirdRateAffine
noncomputable section

/-- The actual integer progression deficit, regarded as a real number. -/
def deficitValue (z : ℤ) : ℝ :=
  (NextProof.Rate.progressionDeficit z : ℝ)

/-- Changes when the first or second actual counting event switches on. -/
def firstJump (z a : ℤ) : ℝ := deficitValue (z+a) - deficitValue z
def secondJump (z b : ℤ) : ℝ := deficitValue (z+b) - deficitValue z

/-- The interaction term between the two actual counting events. -/
def mixedJump (z a b : ℤ) : ℝ :=
  deficitValue (z+a+b) - deficitValue (z+a) - deficitValue (z+b) + deficitValue z

/-- For every real x, the actual deficit integral is an affine expression
in the two event cuts and their maximum.  No cell ordering is assumed. -/
theorem deficit_integral_linear_in_cuts (x : ℝ) :
    NextProof.Rate.deficitIntegral x =
      deficitValue (ActualDeficit.baseOffset x +
          (-5*ActualDeficit.countDirection x) + ActualDeficit.countDirection (8*x))/2 -
      firstJump (ActualDeficit.baseOffset x) (-5*ActualDeficit.countDirection x) *
        RateEventIntegral.eventCut x -
      secondJump (ActualDeficit.baseOffset x) (ActualDeficit.countDirection (8*x)) *
        RateEventIntegral.eventCut (8*x) -
      mixedJump (ActualDeficit.baseOffset x) (-5*ActualDeficit.countDirection x)
        (ActualDeficit.countDirection (8*x)) *
        max (RateEventIntegral.eventCut x) (RateEventIntegral.eventCut (8*x)) := by
  have h := RateEventIntegral.deficitIntegral_exact x
  dsimp only at h
  dsimp only [deficitValue, firstJump, secondJump, mixedJump]
  rw [h]
  ring

/-- The constant term when the eight-scale cut is at least the unit-scale
cut, and the cuts are written as u+v*x. -/
def constantSecondMax (z a b : ℤ) (u₁ u₈ : ℝ) : ℝ :=
  deficitValue (z+a+b)/2 - firstJump z a*u₁ -
    (secondJump z b + mixedJump z a b)*u₈

/-- The slope for the same cut ordering. -/
def slopeSecondMax (z a b : ℤ) (v₁ v₈ : ℝ) : ℝ :=
  -firstJump z a*v₁ - (secondJump z b + mixedJump z a b)*v₈

/-- Actual affine deficit formula when the second event cut is larger. -/
theorem deficit_affine_second_max (x : ℝ) (z a b : ℤ)
    (u₁ v₁ u₈ v₈ : ℝ)
    (hz : ActualDeficit.baseOffset x = z)
    (ha : -5*ActualDeficit.countDirection x = a)
    (hb : ActualDeficit.countDirection (8*x) = b)
    (hc₁ : RateEventIntegral.eventCut x = u₁+v₁*x)
    (hc₈ : RateEventIntegral.eventCut (8*x) = u₈+v₈*x)
    (hle : RateEventIntegral.eventCut x ≤ RateEventIntegral.eventCut (8*x)) :
    NextProof.Rate.deficitIntegral x =
      constantSecondMax z a b u₁ u₈ + slopeSecondMax z a b v₁ v₈*x := by
  rw [deficit_integral_linear_in_cuts, max_eq_right hle]
  simp only [hz, ha, hb, hc₁, hc₈, constantSecondMax, slopeSecondMax]
  ring

/-- The corresponding constant and slope when the first cut is larger. -/
def constantFirstMax (z a b : ℤ) (u₁ u₈ : ℝ) : ℝ :=
  deficitValue (z+a+b)/2 - (firstJump z a + mixedJump z a b)*u₁ -
    secondJump z b*u₈

def slopeFirstMax (z a b : ℤ) (v₁ v₈ : ℝ) : ℝ :=
  -(firstJump z a + mixedJump z a b)*v₁ - secondJump z b*v₈

/-- Actual affine deficit formula when the first event cut is larger. -/
theorem deficit_affine_first_max (x : ℝ) (z a b : ℤ)
    (u₁ v₁ u₈ v₈ : ℝ)
    (hz : ActualDeficit.baseOffset x = z)
    (ha : -5*ActualDeficit.countDirection x = a)
    (hb : ActualDeficit.countDirection (8*x) = b)
    (hc₁ : RateEventIntegral.eventCut x = u₁+v₁*x)
    (hc₈ : RateEventIntegral.eventCut (8*x) = u₈+v₈*x)
    (hle : RateEventIntegral.eventCut (8*x) ≤ RateEventIntegral.eventCut x) :
    NextProof.Rate.deficitIntegral x =
      constantFirstMax z a b u₁ u₈ + slopeFirstMax z a b v₁ v₈*x := by
  rw [deficit_integral_linear_in_cuts, max_eq_left hle]
  simp only [hz, ha, hb, hc₁, hc₈, constantFirstMax, slopeFirstMax]
  ring

end
end KTheta.ThirdRateAffine
