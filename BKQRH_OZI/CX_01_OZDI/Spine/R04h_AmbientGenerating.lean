import CX_01_OZDI.Spine.R04g_WeightedBundle
import CX_01_OZDI.Spine.S03_LocalFunctional

noncomputable section
namespace CX01OZDI

-- Candidate source, not elaborated. Ambient weights need not belong to Kodd.
def ambientWeighted (h : OZDI.Statement) (w : Index → ℂ) (a : Kodd) : ℂ :=
  ∑ᶠ i, w i * (coordinateDerivation h i a : ℂ)

theorem ambientWeighted_eq_sum (h : OZDI.Statement) (w : Index → ℂ)
    (a : Kodd) (s : Finset Index)
    (hs : ∀ i, i ∉ s → coordinateDerivation h i a = 0) :
    ambientWeighted h w a = ∑ i ∈ s, w i * (coordinateDerivation h i a : ℂ) := by
  classical
  unfold ambientWeighted
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  exact hi (by simp [hs i hn])

theorem ambientWeighted_jet (h : OZDI.Statement) (w : Index → ℂ) (j : Index) :
    ambientWeighted h w (nativeJet j) = w j := by
  classical
  rw [ambientWeighted_eq_sum h w _ {j}]
  · simp [coordinateDerivation_jet]
  · intro i hi
    rw [coordinateDerivation_jet, if_neg (by simpa using hi)]

theorem ambientWeighted_add (h : OZDI.Statement) (w : Index → ℂ) (a b : Kodd) :
    ambientWeighted h w (a+b) = ambientWeighted h w a + ambientWeighted h w b := by
  classical
  obtain ⟨s, hs⟩ := common_coordinate_support h a b
  have ha := fun i hi => (hs i hi).1
  have hb := fun i hi => (hs i hi).2
  have hab : ∀ i, i ∉ s → coordinateDerivation h i (a+b) = 0 := by
    intro i hi
    rw [map_add, ha i hi, hb i hi, add_zero]
  rw [ambientWeighted_eq_sum h w _ s hab, ambientWeighted_eq_sum h w _ s ha,
    ambientWeighted_eq_sum h w _ s hb, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_add]
  push_cast
  ring

def resolventWeight (z : ℂ) (i : Index) : ℂ :=
  ∑' n : ℕ, (((-Real.log ((n : ℝ)+1)) ^ i.2 : ℝ) : ℂ) /
    (((n : ℂ)+1) ^ (2*i.1+3) * (1-z/(((n : ℂ)+1)^2)))

def generatingAction (h : OZDI.Statement) (z : ℂ) (a : Kodd) : ℂ :=
  ambientWeighted h (resolventWeight z) a

theorem generatingAction_jet (h : OZDI.Statement) (z : ℂ) (i : Index) :
    generatingAction h z (nativeJet i) = resolventWeight z i :=
  ambientWeighted_jet h _ i

-- Pending: ambient Leibniz and rational linearity, bundle as Derivation ℚ Kodd ℂ.
-- Pending: absolute convergence away from positive integer squares, finite sum/tsum
-- interchange and identification with PFunctional; geometric series on norm z < 1.
end CX01OZDI
