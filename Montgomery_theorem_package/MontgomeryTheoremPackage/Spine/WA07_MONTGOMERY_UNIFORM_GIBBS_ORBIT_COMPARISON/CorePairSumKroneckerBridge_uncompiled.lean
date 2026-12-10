import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreKroneckerLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumCarrierEmbedding_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumExactCollision_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Core-only logarithmic face LI still gives eventual upper pair-sum rigidity.
-/
theorem coreKroneckerFaceLI_to_upperPairSumRigidity
    (hFace : CanonicalFaceCoreKroneckerLogarithmicLI) :
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      (upperFourthWaveletPacket Y shell).PairSumRigid := by
  obtain ⟨C, hC, N₀, hgap⟩ :=
    hFace 0 (1 / 4 : ℝ) (by norm_num) (by norm_num)
  refine ⟨0, ?_⟩
  intro Y shell _hY _hActive i j k l hfreq
  let h := upperShellHeight Y shell
  have htarget : ∀ᶠ H : ℕ in atTop, 2 * h ≤ faceCoreHeight H :=
    (faceCoreHeight_tendsto_atTop.eventually (eventually_ge_atTop (2 * h)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 htarget
  let H := max N₀ N₁
  have hHN₀ : N₀ ≤ H := le_max_left _ _
  have hHN₁ : N₁ ≤ H := le_max_right _ _
  have hheight : 2 * h ≤ faceCoreHeight H := hN₁ H hHN₁
  let e := zetaCriticalZeroUpToHeightEmbedding hheight
  let a₀ := upperFourthIndexEquivZero Y shell i
  let b₀ := upperFourthIndexEquivZero Y shell j
  let c₀ := upperFourthIndexEquivZero Y shell k
  let d₀ := upperFourthIndexEquivZero Y shell l
  let a := e a₀
  let b := e b₀
  let c := e c₀
  let d := e d₀
  by_contra hmatch
  push_neg at hmatch
  have hnotPair : ¬ PairMatch a b c d := by
    intro hp
    rcases hp with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · apply hmatch
      left
      exact ⟨(upperFourthIndexEquivZero Y shell).injective (e.injective hac),
        (upperFourthIndexEquivZero Y shell).injective (e.injective hbd)⟩
    · apply hmatch
      right
      exact ⟨(upperFourthIndexEquivZero Y shell).injective (e.injective had),
        (upperFourthIndexEquivZero Y shell).injective (e.injective hbc)⟩
  have hcoeffNonzero :
      ∃ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        fourZeroRelationCoefficient a b c d s ≠ 0 := by
    by_contra hz
    push_neg at hz
    exact hnotPair
      ((fourZeroCoefficientZero_iff_pairMatch
        (T := faceCoreHeight H) a b c d).mp hz)
  have hbudget :
      ∀ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        Int.natAbs (fourZeroRelationCoefficient a b c d s) ≤
          faceCoreKroneckerCoefficientBudget (1 / 4 : ℝ) H := by
    intro s
    unfold faceCoreKroneckerCoefficientBudget
    exact (fourZeroRelationCoefficient_natAbs_le_two a b c d s).trans
      (faceKroneckerQuarterBudget_ge_two (faceCoreHeight H))
  have hgap' := hgap H hHN₀
    (fourZeroRelationCoefficient a b c d) hbudget hcoeffNonzero
  have hsum :
      (∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        (fourZeroRelationCoefficient a b c d s : ℝ) * s.1.im) = 0 := by
    rw [sum_fourZeroRelationCoefficient_mul_im]
    dsimp [a, b, c, d, e, a₀, b₀, c₀, d₀]
    simp only [zetaCriticalZeroUpToHeightEmbedding]
    rw [← upperFourth_frequency_eq_zero_im,
      ← upperFourth_frequency_eq_zero_im,
      ← upperFourth_frequency_eq_zero_im,
      ← upperFourth_frequency_eq_zero_im]
    unfold upperFourthPairFrequency at hfreq
    linarith
  rw [hsum, abs_zero] at hgap'
  have hpos :
      0 < C * Real.exp
        (-(Real.rpow (faceHeight H) (1 + faceELIEpsilon 0))) := by
    exact mul_pos hC (Real.exp_pos _)
  linarith

/--
Shared reconstruction using the weaker core-only face donor.
-/
theorem coreFaceKronecker_and_nonzeroMixing_to_flexiblePairSum
    (hFace : CanonicalFaceCoreKroneckerLogarithmicLI)
    (hMix : CriticalHighShellNonzeroPairMixingFlexibleLaw) :
    CriticalHighShellCenteredPairSumFlexibleLaw := by
  rcases hMix with ⟨η, hMixη⟩
  refine ⟨η, ?_⟩
  exact nonzeroMixing_to_centeredPairSum
    pairSumRigidExactCollisionBound
    (coreKroneckerFaceLI_to_upperPairSumRigidity hFace)
    hMixη

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
