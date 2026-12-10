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

theorem transitionMS_implies_flexiblePrimeDonor
    (hMS : TransitionMSFourthUpper)
    (hCenter : PrimeFourthCenteringBound)
    (hAbs : ∀ δ : ℝ, TransitionLogAbsorptionAt δ)
    (δ : ℝ) (hδ : 0 < δ) :
    PrimeConnectedFourthFlexibleLogSavingAt δ := by
  refine ⟨hδ, ?_⟩
  intro C₀ hC₀
  obtain ⟨C, hC, X₁, hX₁, hMSb⟩ := hMS C₀ hC₀
  obtain ⟨X₂, hX₂, hAb⟩ := hAbs δ hδ C₀ hC₀
  refine ⟨16 * C, by positivity, max X₁ X₂, ?_, ?_⟩
  · exact lt_of_lt_of_le hX₁ (le_max_left _ _)
  · intro X hX ℓ hℓ hlow hupp
    have hX1 : X₁ ≤ X := (le_max_left X₁ X₂).trans hX
    have hX2 : X₂ ≤ X := (le_max_right X₁ X₂).trans hX
    have hm := hMSb X hX1 ℓ hℓ hlow hupp
    have hc := hCenter X (hX₁.trans_le hX1) ℓ
    have ha := hAb X hX2 ℓ hℓ hlow hupp
    have hcum :=
      (primeWindowFourthCumulantPos_le_centeredFourth X ℓ).trans hc
    let L := primeFourthLogWeight X ℓ
    have hL : 0 < L := lt_of_lt_of_le zero_lt_one
      (primeFourthLogWeight_one_le X ℓ)
    have hXpos : 0 < X := hX₁.trans_le hX1
    have hℓnonneg : 0 ≤ (ℓ : ℝ) := by positivity
    have hCnonneg : 0 ≤ 16 * C := by positivity
    have hmoment :
        primeWindowFourthCumulantPos X ℓ ≤
          16 * C * (ℓ : ℝ) ^ 2 * L ^ 2 := by
      calc
        _ ≤ 16 * primeWindowFourthMoment X ℓ := hcum
        _ ≤ 16 * (C * (ℓ : ℝ) ^ 2 * L ^ 2) :=
          mul_le_mul_of_nonneg_left hm (by norm_num)
        _ = _ := by ring
    have habs :
        ((ℓ : ℝ) / X) * L ^ (6 + δ) ≤ 1 := by
      simpa [L] using ha
    have hpow :
        L ^ (6 + δ) = L ^ (4 + δ) * L ^ 2 := by
      rw [← Real.rpow_add hL.le]
      ring_nf
    have hscale :
        (ℓ : ℝ) ^ 2 * L ^ 2 ≤
          X * (ℓ : ℝ) / L ^ (4 + δ) := by
      rw [hpow] at habs
      have hden : 0 < L ^ (4 + δ) := Real.rpow_pos_of_pos hL _
      have hXne : X ≠ 0 := hXpos.ne'
      calc
        (ℓ : ℝ) ^ 2 * L ^ 2
            = X * (ℓ : ℝ) *
                (((ℓ : ℝ) / X) * L ^ (4 + δ) * L ^ 2) /
                  L ^ (4 + δ) := by
              field_simp [hXne, hden.ne']
              ring
        _ ≤ X * (ℓ : ℝ) * 1 / L ^ (4 + δ) := by
              apply div_le_div_of_nonneg_right
              · exact mul_le_mul_of_nonneg_left habs
                  (mul_nonneg hXpos.le hℓnonneg)
              · exact hden.le
        _ = X * (ℓ : ℝ) / L ^ (4 + δ) := by ring
    exact hmoment.trans
      (mul_le_mul_of_nonneg_left hscale hCnonneg)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
