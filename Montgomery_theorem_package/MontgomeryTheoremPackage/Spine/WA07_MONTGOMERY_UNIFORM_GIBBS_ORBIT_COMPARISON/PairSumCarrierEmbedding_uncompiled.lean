import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumRigidity_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Monotone height embedding for the actual critical-line zero carrier. -/
noncomputable def zetaCriticalZeroUpToHeightEmbedding
    {A B : ℝ} (hAB : A ≤ B) :
    ZetaCriticalZeroUpToHeight A ↪ ZetaCriticalZeroUpToHeight B where
  toFun s := ⟨s.1, by
    refine ⟨s.property.1, s.property.2.1, s.property.2.2.1, ?_⟩
    exact s.property.2.2.2.trans hAB⟩
  inj' := by
    intro s t h
    apply Subtype.ext
    exact congrArg Subtype.val h

/-- Exact zero-coordinate carrier behind one upper fourth-wavelet packet. -/
noncomputable def upperFourthIndexEquivZero
    (Y shell : ℕ) :
    Fin (upperFourthWaveletPacket Y shell).n ≃
      ZetaCriticalZeroUpToHeight (2 * upperShellHeight Y shell) := by
  unfold upperFourthWaveletPacket
  dsimp
  simpa using
    (criticalZeroEquivFin (2 * upperShellHeight Y shell)).symm

@[simp] theorem upperFourth_frequency_eq_zero_im
    (Y shell : ℕ)
    (i : Fin (upperFourthWaveletPacket Y shell).n) :
    (upperFourthWaveletPacket Y shell).frequency i =
      (upperFourthIndexEquivZero Y shell i).1.im := by
  simp [upperFourthWaveletPacket, upperFourthIndexEquivZero,
    zetaSinePacketUpToHeight, criticalZeroEquivFin]

/--
Integer coefficient vector for the relation
  a + b - c - d.
Repeated coordinates are automatically combined.
-/
def fourZeroRelationCoefficient
    {T : ℝ}
    (a b c d : ZetaCriticalZeroUpToHeight T)
    (s : ZetaCriticalZeroUpToHeight T) : ℤ :=
  (if s = a then 1 else 0) +
  (if s = b then 1 else 0) -
  (if s = c then 1 else 0) -
  (if s = d then 1 else 0)

/-- Every coefficient of a four-zero pair-sum relation has absolute value at most two. -/
theorem fourZeroRelationCoefficient_natAbs_le_two
    {T : ℝ}
    (a b c d s : ZetaCriticalZeroUpToHeight T) :
    Int.natAbs (fourZeroRelationCoefficient a b c d s) ≤ 2 := by
  classical
  unfold fourZeroRelationCoefficient
  split_ifs <;> norm_num

/-- Exact linear-form identity attached to the four-zero coefficient vector. -/
theorem sum_fourZeroRelationCoefficient_mul_im
    {T : ℝ}
    (a b c d : ZetaCriticalZeroUpToHeight T) :
    (∑ s : ZetaCriticalZeroUpToHeight T,
      (fourZeroRelationCoefficient a b c d s : ℝ) * s.1.im)
      =
    a.1.im + b.1.im - c.1.im - d.1.im := by
  classical
  unfold fourZeroRelationCoefficient
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Pair-match predicate for ordered coordinates modulo swap. -/
def PairMatch
    {T : ℝ}
    (a b c d : ZetaCriticalZeroUpToHeight T) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/--
Finite combinatorial bridge target:
if the coefficient vector a+b-c-d is identically zero, then the two pairs
agree as multisets.
-/
def FourZeroCoefficientZeroIffPairMatch : Prop :=
  ∀ T : ℝ,
    ∀ a b c d : ZetaCriticalZeroUpToHeight T,
      (∀ s, fourZeroRelationCoefficient a b c d s = 0) ↔
        PairMatch a b c d

/--
Literal upper-packet version of the same finite combinatorics.
-/
def UpperPairRelationCoefficientBridge : Prop :=
  ∀ Y shell : ℕ,
    ∀ i j k l : Fin (upperFourthWaveletPacket Y shell).n,
      ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) →
      ∃ s : ZetaCriticalZeroUpToHeight (2 * upperShellHeight Y shell),
        fourZeroRelationCoefficient
          (upperFourthIndexEquivZero Y shell i)
          (upperFourthIndexEquivZero Y shell j)
          (upperFourthIndexEquivZero Y shell k)
          (upperFourthIndexEquivZero Y shell l)
          s ≠ 0

/--
Asymptotic carrier-admission target for applying the face Kronecker donor to an
upper shell: choose a face height above 2h while retaining coefficient budget
at least two.
-/
def UpperShellAdmittedToFaceKroneckerCarrier : Prop :=
  ∃ N : ℕ, ∀ Y shell : ℕ,
    N ≤ Y →
    upperFourthActive Y shell →
    ∃ H : ℕ,
      2 * upperShellHeight Y shell ≤ faceHeight H ∧
      2 ≤ faceKroneckerCoefficientBudget (1 / 4 : ℝ) (faceHeight H)

/--
Once the finite pair relation and carrier-admission bridges are supplied, the
logarithmic face small-divisor law gives eventual pair-sum rigidity.
-/
def KroneckerFaceLIToUpperPairSumRigidity_reduced : Prop :=
  FourZeroCoefficientZeroIffPairMatch →
  UpperShellAdmittedToFaceKroneckerCarrier →
  CanonicalFaceKroneckerLogarithmicLI →
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      (upperFourthWaveletPacket Y shell).PairSumRigid

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
