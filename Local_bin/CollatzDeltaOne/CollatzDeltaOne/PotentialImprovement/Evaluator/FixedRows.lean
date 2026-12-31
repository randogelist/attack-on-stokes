import CollatzDeltaOne.PotentialImprovement.Evaluator.main
import CollatzDeltaOne.PotentialImprovement.Spine.FixedProductSound

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

def uRows (K : ℕ) : List (ℕ × ℕ) :=
  rows.map (fun r => (r.1*1000000,10000*r.2.1*(1000000+r.2.2.2*K)))

def uDown (K : ℕ) : ℕ := powerDown33 P (recursiveDown P (uRows K))
def uUp (K : ℕ) : ℕ := powerUp33 P (recursiveUp P (uRows K))

def fRows (K : ℕ) : List (ℕ × ℕ) :=
  (1,64) :: (List.replicate 32 (727867648158,10^12)) ++
  rows.flatMap (fun r => List.replicate r.2.2.2
    (525333*49999999*10^16*(1000000+r.2.2.2*K),
     1000000*(49999999-r.2.2.1)*r.1*r.2.2.2*K))

def fDown (K : ℕ) : ℕ := recursiveDown P (fRows K)
def fUp (K : ℕ) : ℕ := recursiveUp P (fRows K)

theorem uEnclosure (K : ℕ) (h : ∀ r ∈ uRows K, 0 < r.2) :
    (uDown K : ℝ)/P ≤ (exactProduct (uRows K))^33 ∧
    (exactProduct (uRows K))^33 ≤ (uUp K : ℝ)/P := by
  have hp : 0 < P := by decide
  constructor
  · exact (powerDown33_sound P _ hp).trans
      (pow_le_pow_left₀ (by positivity) (recursiveDown_sound P hp _ h) 33)
  · exact (pow_le_pow_left₀ (exactProduct_nonneg _) (recursiveUp_sound P hp _ h) 33).trans
      (powerUp33_sound P _ hp)

theorem fEnclosure (K : ℕ) (h : ∀ r ∈ fRows K, 0 < r.2) :
    (fDown K : ℝ)/P ≤ exactProduct (fRows K) ∧
    exactProduct (fRows K) ≤ (fUp K : ℝ)/P :=
  ⟨recursiveDown_sound P (by decide) _ h, recursiveUp_sound P (by decide) _ h⟩

end CollatzDeltaOne.PotentialImprovement.Evaluator
