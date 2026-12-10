import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumCarrierEmbedding_uncompiled
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- At eta=1/4 the quantitative Kronecker obstruction budget always contains 2. -/
theorem faceKroneckerQuarterBudget_ge_two (T : ℝ) :
    2 ≤ faceKroneckerCoefficientBudget (1 / 4 : ℝ) T := by
  unfold faceKroneckerCoefficientBudget
  have harg :
      (8 : ℝ) ≤
        ((criticalZeroCoordinateCount T : ℝ) + 2) / (1 / 4 : ℝ) := by
    positivity
  have hlog8 : (2 : ℝ) < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    nlinarith [Real.log_two_gt_d9]
  have hlog :
      Real.log 8 ≤
        Real.log (((criticalZeroCoordinateCount T : ℝ) + 2) / (1 / 4 : ℝ)) := by
    exact Real.log_le_log (by norm_num) harg
  have hinside :
      (2 : ℝ) ≤
        (1 / 4 : ℝ)⁻¹ *
          Real.log (((criticalZeroCoordinateCount T : ℝ) + 2) / (1 / 4 : ℝ)) := by
    norm_num
    nlinarith
  have hceil := Nat.le_ceil
    ((1 / 4 : ℝ)⁻¹ *
      Real.log (((criticalZeroCoordinateCount T : ℝ) + 2) / (1 / 4 : ℝ)))
  exact_mod_cast hinside.trans hceil

/-- Choose a face carrier above any prescribed upper-shell zero height. -/
noncomputable def faceCarrierAbove (H₀ : ℕ) (T : ℝ) : ℕ :=
  max H₀ (Nat.ceil T)

theorem faceCarrierAbove_ge_base (H₀ : ℕ) (T : ℝ) :
    H₀ ≤ faceCarrierAbove H₀ T := by
  unfold faceCarrierAbove
  exact le_max_left _ _

theorem faceCarrierAbove_height_ge
    (H₀ : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    T ≤ faceHeight (faceCarrierAbove H₀ T) := by
  unfold faceCarrierAbove faceHeight
  have hceil : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
  have hmax :
      (Nat.ceil T : ℝ) ≤ (max H₀ (Nat.ceil T) : ℕ) := by
    exact_mod_cast le_max_right H₀ (Nat.ceil T)
  linarith

/--
The logarithmic face LI law itself gives eventual pair-sum rigidity of every
active upper fourth-wavelet packet.
-/
theorem kroneckerFaceLI_to_upperPairSumRigidity
    (hFace : CanonicalFaceKroneckerLogarithmicLI) :
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      (upperFourthWaveletPacket Y shell).PairSumRigid := by
  obtain ⟨C, hC, N₀, hgap⟩ :=
    hFace 0 (1 / 4 : ℝ) (by norm_num) (by norm_num)
  refine ⟨0, ?_⟩
  intro Y shell _hY _hActive i j k l hfreq
  let h := upperShellHeight Y shell
  have hh : 0 ≤ 2 * h := by
    dsimp [h, upperShellHeight, upperBlockY]
    positivity
  let H := faceCarrierAbove N₀ (2 * h)
  have hHN : N₀ ≤ H := by
    dsimp [H]
    exact faceCarrierAbove_ge_base N₀ (2 * h)
  have hheight : 2 * h ≤ faceHeight H := by
    dsimp [H]
    exact faceCarrierAbove_height_ge N₀ hh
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
      constructor
      · exact (upperFourthIndexEquivZero Y shell).injective (e.injective hac)
      · exact (upperFourthIndexEquivZero Y shell).injective (e.injective hbd)
    · apply hmatch
      right
      constructor
      · exact (upperFourthIndexEquivZero Y shell).injective (e.injective had)
      · exact (upperFourthIndexEquivZero Y shell).injective (e.injective hbc)
  have hcoeffNonzero :
      ∃ s : ZetaCriticalZeroUpToHeight (faceHeight H),
        fourZeroRelationCoefficient a b c d s ≠ 0 := by
    by_contra hz
    push_neg at hz
    exact hnotPair
      ((fourZeroCoefficientZero_iff_pairMatch
        (T := faceHeight H) a b c d).mp hz)
  have hbudget :
      ∀ s : ZetaCriticalZeroUpToHeight (faceHeight H),
        Int.natAbs (fourZeroRelationCoefficient a b c d s) ≤
          faceKroneckerCoefficientBudget (1 / 4 : ℝ) (faceHeight H) := by
    intro s
    exact (fourZeroRelationCoefficient_natAbs_le_two a b c d s).trans
      (faceKroneckerQuarterBudget_ge_two (faceHeight H))
  have hgap' := hgap H hHN
    (fourZeroRelationCoefficient a b c d) hbudget hcoeffNonzero
  have hsumUpper :
      (∑ s : ZetaCriticalZeroUpToHeight (faceHeight H),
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
  rw [hsumUpper, abs_zero] at hgap'
  have hpos :
      0 < C * Real.exp
        (-(Real.rpow (faceHeight H) (1 + faceELIEpsilon 0))) := by
    exact mul_pos hC (Real.exp_pos _)
  linarith

/-- The historical bridge target is discharged by the explicit theorem above. -/
theorem kroneckerFaceLIToUpperPairSumRigidity :
    KroneckerFaceLIToUpperPairSumRigidity :=
  kroneckerFaceLI_to_upperPairSumRigidity

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
