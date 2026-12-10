import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairWeightedComplexity_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthFlexibleSaving_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
RH-optimized weighted pair complexity gives the exact flexible centered-pair
logarithmic saving consumed by the existing WA04 receiver.

No logarithmic reserve is lost: 6+eta from pair complexity minus the two
logarithmic powers in V_h^2 leaves exactly 4+eta.
-/
theorem weightedPairComplexityRHLogSaving_to_flexiblePairSum
    (hSq : CriticalHighShellRHPairCorrelationSquareMassLaw)
    (hPair : CriticalHighShellWeightedPairComplexityRHLogSaving) :
    CriticalHighShellCenteredPairSumFlexibleLaw := by
  rcases hSq with ⟨C₂, hC₂, N₂, hSq⟩
  rcases hPair with ⟨η, C₁, hη, hC₁, N₁, hPair⟩
  refine ⟨η, hη, C₁ * C₂ ^ 2,
    mul_nonneg hC₁ (sq_nonneg C₂), max N₁ N₂, ?_⟩
  intro Y shell hY hActive
  have hY₁ : N₁ ≤ Y := (le_max_left N₁ N₂).trans hY
  have hY₂ : N₂ ≤ Y := (le_max_right N₁ N₂).trans hY
  have hFactor := hPair Y shell hY₁ hActive
  have hcenter := centeredPairEnergy_le_weightedPairComplexity Y shell
  have hfactor := hFactor.2
  rw [upperFourthPairWeightSquareTotal_eq] at hfactor
  have hE :
      upperFourthCenteredPairSumEnergy Y shell ≤
        (C₁ * (1 + upperShellHeight Y shell) /
            Real.rpow (upperFourthLogWeight Y shell) (6 + η)) *
          (upperFourthPairCoefficientSquareMass Y shell) ^ 2 :=
    hcenter.trans hfactor
  have hV := hSq Y shell hY₂ hActive
  have hV0 : 0 ≤ upperFourthPairCoefficientSquareMass Y shell := by
    unfold upperFourthPairCoefficientSquareMass
    positivity
  have hV2 :
      (upperFourthPairCoefficientSquareMass Y shell) ^ 2 ≤
        (C₂ * upperFourthLogWeight Y shell /
          (1 + upperShellHeight Y shell)) ^ 2 :=
    pow_le_pow_left₀ hV0 hV 2
  have hK0 :
      0 ≤ C₁ * (1 + upperShellHeight Y shell) /
          Real.rpow (upperFourthLogWeight Y shell) (6 + η) := by
    positivity
  have hE2 :
      upperFourthCenteredPairSumEnergy Y shell ≤
        (C₁ * (1 + upperShellHeight Y shell) /
            Real.rpow (upperFourthLogWeight Y shell) (6 + η)) *
          (C₂ * upperFourthLogWeight Y shell /
            (1 + upperShellHeight Y shell)) ^ 2 := by
    exact hE.trans
      (mul_le_mul_of_nonneg_left hV2 hK0)
  let L := upperFourthLogWeight Y shell
  let d := 1 + upperShellHeight Y shell
  have hL : 0 < L := by
    dsimp [L, upperFourthLogWeight]
    positivity
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hpow :
      Real.rpow L (6 + η) =
        Real.rpow L (4 + η) * L ^ 2 := by
    calc
      Real.rpow L (6 + η)
        = Real.rpow L ((4 + η) + 2) := by congr 1 <;> ring
      _ = Real.rpow L (4 + η) * Real.rpow L 2 :=
        Real.rpow_add hL (4 + η) 2
      _ = Real.rpow L (4 + η) * L ^ 2 := by
        rw [Real.rpow_two]
  have halg :
      (C₁ * d / Real.rpow L (6 + η)) *
          (C₂ * L / d) ^ 2 =
        (C₁ * C₂ ^ 2) /
          (d * Real.rpow L (4 + η)) := by
    rw [hpow]
    have hp : Real.rpow L (4 + η) ≠ 0 :=
      (Real.rpow_pos_of_pos hL _).ne'
    field_simp [hd.ne', hL.ne', hp]
    ring
  dsimp [L, d] at halg
  exact hE2.trans_eq halg

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
