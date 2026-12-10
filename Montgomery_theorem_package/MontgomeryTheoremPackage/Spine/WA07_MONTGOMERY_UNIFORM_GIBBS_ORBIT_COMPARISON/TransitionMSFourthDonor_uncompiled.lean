import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PrimeConnectedFourthFlexibleDonor_uncompiled

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

def primeWindowFourthMoment (X : ℝ) (ℓ : ℕ) : ℝ :=
  ⨍ x in X..(2 * X), |primeWindowError ℓ x| ^ 4

def TransitionMSFourthUpper : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ →
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ X₀ : ℝ, 0 < X₀ ∧
        ∀ X : ℝ, X₀ ≤ X →
          ∀ ℓ : ℕ, 1 ≤ ℓ →
            X ^ (1 / 10 : ℝ) ≤ (ℓ : ℝ) →
            (ℓ : ℝ) ≤ C₀ * X / Real.log (Real.log X) →
            primeWindowFourthMoment X ℓ ≤
              C * (ℓ : ℝ) ^ 2 *
                (primeFourthLogWeight X ℓ) ^ 2

theorem primeWindowFourthCumulantPos_le_centeredFourth
    (X : ℝ) (ℓ : ℕ) :
    primeWindowFourthCumulantPos X ℓ ≤
      primeWindowCenteredFourth X ℓ := by
  unfold primeWindowFourthCumulantPos primeWindowFourthCumulant
  have hvar : 0 ≤ (primeWindowVariance X ℓ) ^ 2 := sq_nonneg _
  have hfourth : 0 ≤ primeWindowCenteredFourth X ℓ := by
    unfold primeWindowCenteredFourth
    positivity
  exact max_le hfourth (by linarith)

def PrimeFourthCenteringBound : Prop :=
  ∀ X : ℝ, 0 < X →
    ∀ ℓ : ℕ,
      primeWindowCenteredFourth X ℓ ≤
        16 * primeWindowFourthMoment X ℓ

def TransitionLogAbsorptionAt (δ : ℝ) : Prop :=
  0 < δ →
    ∀ C₀ : ℝ, 0 < C₀ →
      ∃ X₀ : ℝ, 0 < X₀ ∧
        ∀ X : ℝ, X₀ ≤ X →
          ∀ ℓ : ℕ, 1 ≤ ℓ →
            X ^ (1 / 10 : ℝ) ≤ (ℓ : ℝ) →
            (ℓ : ℝ) ≤ C₀ * X / Real.log (Real.log X) →
            ((ℓ : ℝ) / X) *
                (primeFourthLogWeight X ℓ) ^ (6 + δ) ≤ 1

def TransitionMSImpliesFlexiblePrimeDonor : Prop :=
  TransitionMSFourthUpper →
    PrimeFourthCenteringBound →
    (∀ δ : ℝ, TransitionLogAbsorptionAt δ) →
    ∀ δ : ℝ, 0 < δ →
      PrimeConnectedFourthFlexibleLogSavingAt δ

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
