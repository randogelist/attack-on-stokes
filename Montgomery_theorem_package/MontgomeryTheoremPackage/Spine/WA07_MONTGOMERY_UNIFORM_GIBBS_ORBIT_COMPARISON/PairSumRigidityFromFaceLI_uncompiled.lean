import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumRigidityFinite_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceKroneckerLogarithmicLI_uncompiled
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Exact critical-zero coordinate represented by one H4 packet index. -/
noncomputable def upperFourthIndexEquivZero
    (Y shell : ℕ) :
    Fin (upperFourthWaveletPacket Y shell).n ≃
      ZetaCriticalZeroUpToHeight (2 * upperShellHeight Y shell) := by
  simpa [upperFourthWaveletPacket, zetaSinePacketUpToHeight] using
    (criticalZeroEquivFin (2 * upperShellHeight Y shell)).symm

@[simp] theorem upperFourth_frequency_eq_zero_im
    (Y shell : ℕ)
    (i : Fin (upperFourthWaveletPacket Y shell).n) :
    (upperFourthWaveletPacket Y shell).frequency i =
      (upperFourthIndexEquivZero Y shell i).1.im := by
  simp [upperFourthWaveletPacket, upperFourthIndexEquivZero,
    zetaSinePacketUpToHeight]

/-- Face height chosen large enough to contain one H4 carrier and satisfy the
fixed face-LI threshold. -/
def pairRigidityFaceHeightIndex
    (N Y shell : ℕ) : ℕ :=
  max N (Nat.ceil (2 * upperShellHeight Y shell))

/-- The H4 carrier height lies below the chosen face carrier height. -/
theorem upperFourth_height_le_pairRigidityFaceHeight
    (N Y shell : ℕ) :
    2 * upperShellHeight Y shell ≤
      faceHeight (pairRigidityFaceHeightIndex N Y shell) := by
  have hceil :
      2 * upperShellHeight Y shell ≤
        (Nat.ceil (2 * upperShellHeight Y shell) : ℝ) :=
    Nat.le_ceil _
  have hmax :
      (Nat.ceil (2 * upperShellHeight Y shell) : ℝ) ≤
        (pairRigidityFaceHeightIndex N Y shell : ℝ) := by
    exact_mod_cast
      (le_max_right N (Nat.ceil (2 * upperShellHeight Y shell)))
  unfold faceHeight
  exact hceil.trans (hmax.trans (by linarith))

/-- Embed an H4 critical zero into the chosen face carrier. -/
noncomputable def upperFourthZeroToFace
    (N Y shell : ℕ)
    (s : ZetaCriticalZeroUpToHeight (2 * upperShellHeight Y shell)) :
    ZetaCriticalZeroUpToHeight
      (faceHeight (pairRigidityFaceHeightIndex N Y shell)) :=
  ⟨s.1, ⟨s.property.1, s.property.2.1, s.property.2.2.1,
    s.property.2.2.2.trans
      (upperFourth_height_le_pairRigidityFaceHeight N Y shell)⟩⟩

theorem upperFourthZeroToFace_injective
    (N Y shell : ℕ) :
    Function.Injective (upperFourthZeroToFace N Y shell) := by
  intro s t h
  exact Subtype.ext (congrArg Subtype.val h)

/-- Integer multiplicity difference between two unordered pairs. -/
def pairRelationCoeff
    {α : Type*} [DecidableEq α]
    (a b c d s : α) : ℤ :=
  (if s = a then 1 else 0) +
  (if s = b then 1 else 0) -
  (if s = c then 1 else 0) -
  (if s = d then 1 else 0)

/-- Every two-pair relation coefficient has absolute value at most two. -/
theorem pairRelationCoeff_natAbs_le_two
    {α : Type*} [DecidableEq α]
    (a b c d s : α) :
    Int.natAbs (pairRelationCoeff a b c d s) ≤ 2 := by
  unfold pairRelationCoeff
  split_ifs <;> norm_num <;> omega

/-- If the two unordered pairs are not the same up to swap, the relation
coefficient vector is nonzero. -/
theorem pairRelationCoeff_exists_ne_zero_of_not_pair
    {α : Type*} [DecidableEq α]
    {a b c d : α}
    (hnot : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    ∃ s : α, pairRelationCoeff a b c d s ≠ 0 := by
  by_contra h
  push_neg at h
  have ha := h a
  have hb := h b
  have hc := h c
  have hd := h d
  simp [pairRelationCoeff] at ha hb hc hd
  split_ifs at ha hb hc hd <;> grind

/-- Linear form represented by the two-pair coefficient vector. -/
theorem sum_pairRelationCoeff_mul
    {α : Type*} [Fintype α] [DecidableEq α]
    (a b c d : α) (f : α → ℝ) :
    (∑ s : α, (pairRelationCoeff a b c d s : ℝ) * f s)
      = f a + f b - f c - f d := by
  classical
  unfold pairRelationCoeff
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- For eta=1/4, the quantitative-Kronecker coefficient cutoff already
contains coefficients of absolute value two, at every height. -/
theorem faceKroneckerQuarterBudget_ge_two (T : ℝ) :
    2 ≤ faceKroneckerCoefficientBudget (1 / 4 : ℝ) T := by
  let M : ℝ := criticalZeroCoordinateCount T
  have hM : 0 ≤ M := by
    dsimp [M, criticalZeroCoordinateCount]
    positivity
  have harg :
      (2 : ℝ) ≤ (M + 2) / (1 / 4 : ℝ) := by
    norm_num
    linarith
  have hlog :
      Real.log 2 ≤
        Real.log ((M + 2) / (1 / 4 : ℝ)) :=
    Real.log_le_log (by norm_num) harg
  have hlarge :
      (2 : ℝ) ≤
        (1 / 4 : ℝ)⁻¹ *
          Real.log ((M + 2) / (1 / 4 : ℝ)) := by
    norm_num
    nlinarith [Real.log_two_gt_d9]
  unfold faceKroneckerCoefficientBudget
  exact_mod_cast
    hlarge.trans (Nat.le_ceil
      ((1 / 4 : ℝ)⁻¹ *
        Real.log (((criticalZeroCoordinateCount T : ℝ) + 2) /
          (1 / 4 : ℝ))))

/--
The logarithmic face small-divisor law rules out every non-Wick exact
pair-sum relation in every H4 packet.
-/
theorem kroneckerFaceLI_to_upperPairSumRigidity :
    KroneckerFaceLIToUpperPairSumRigidity := by
  intro hLI
  obtain ⟨C, hC, N₀, hGap⟩ :=
    hLI 0 (1 / 4 : ℝ) (by norm_num) (by norm_num)
  refine ⟨0, ?_⟩
  intro Y shell _hY _hActive
  intro i j k l hsum
  by_contra hpair
  push_neg at hpair
  let Hf := pairRigidityFaceHeightIndex N₀ Y shell
  have hHf : N₀ ≤ Hf := by
    dsimp [Hf, pairRigidityFaceHeightIndex]
    exact le_max_left _ _
  let zi :=
    upperFourthZeroToFace N₀ Y shell
      (upperFourthIndexEquivZero Y shell i)
  let zj :=
    upperFourthZeroToFace N₀ Y shell
      (upperFourthIndexEquivZero Y shell j)
  let zk :=
    upperFourthZeroToFace N₀ Y shell
      (upperFourthIndexEquivZero Y shell k)
  let zl :=
    upperFourthZeroToFace N₀ Y shell
      (upperFourthIndexEquivZero Y shell l)
  let coeff :
      ZetaCriticalZeroUpToHeight (faceHeight Hf) → ℤ :=
    fun s => pairRelationCoeff zi zj zk zl s
  have hcoeff :
      ∀ s, Int.natAbs (coeff s) ≤
        faceKroneckerCoefficientBudget (1 / 4 : ℝ) (faceHeight Hf) := by
    intro s
    exact (pairRelationCoeff_natAbs_le_two zi zj zk zl s).trans
      (faceKroneckerQuarterBudget_ge_two (faceHeight Hf))
  have hnotFace :
      ¬ ((zi = zk ∧ zj = zl) ∨ (zi = zl ∧ zj = zk)) := by
    intro hp
    apply hpair
    rcases hp with hp | hp
    · left
      constructor
      · apply (upperFourthIndexEquivZero Y shell).injective
        apply upperFourthZeroToFace_injective N₀ Y shell
        exact hp.1
      · apply (upperFourthIndexEquivZero Y shell).injective
        apply upperFourthZeroToFace_injective N₀ Y shell
        exact hp.2
    · right
      constructor
      · apply (upperFourthIndexEquivZero Y shell).injective
        apply upperFourthZeroToFace_injective N₀ Y shell
        exact hp.1
      · apply (upperFourthIndexEquivZero Y shell).injective
        apply upperFourthZeroToFace_injective N₀ Y shell
        exact hp.2
  have hcoeffnz :
      ∃ s, coeff s ≠ 0 :=
    pairRelationCoeff_exists_ne_zero_of_not_pair hnotFace
  have hgap := hGap Hf hHf coeff hcoeff hcoeffnz
  have hsumzero :
      (∑ s : ZetaCriticalZeroUpToHeight (faceHeight Hf),
          (coeff s : ℝ) * s.1.im) = 0 := by
    rw [sum_pairRelationCoeff_mul zi zj zk zl (fun s => s.1.im)]
    change
      (upperFourthWaveletPacket Y shell).frequency i +
        (upperFourthWaveletPacket Y shell).frequency j -
        (upperFourthWaveletPacket Y shell).frequency k -
        (upperFourthWaveletPacket Y shell).frequency l = 0
    rw [sub_eq_zero]
    linarith
  rw [hsumzero, abs_zero] at hgap
  have hpos :
      0 <
        C * Real.exp
          (-(Real.rpow (faceHeight Hf)
            (1 + faceELIEpsilon 0))) := by
    positivity
  linarith

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage


/--
With the shared logarithmic face donor available, the flexible upper research
leaf can be narrowed from the whole centered pair-sum energy to only the
nonzero-frequency mixing energy.
-/
theorem faceLI_and_nonzeroMixingFlexible_to_centeredPairSumFlexible
    (hFace : CanonicalFaceKroneckerLogarithmicLI)
    (hMix : CriticalHighShellNonzeroPairMixingFlexibleLaw) :
    CriticalHighShellCenteredPairSumFlexibleLaw := by
  rcases hMix with ⟨η, hMixη⟩
  refine ⟨η, ?_⟩
  exact
    faceLI_and_nonzeroMixing_to_centeredPairSum
      kroneckerFaceLI_to_upperPairSumRigidity
      pairSumRigidExactCollisionBound
      hFace hMixη
