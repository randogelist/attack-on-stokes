import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellExactMixingDini_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumRigidityFromFaceLI_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Global Sidon/pair-sum rigidity of actual positive critical-line zero ordinates.

This asks only that an exact equality of two pair sums is a permutation match.
There is no quantitative small-divisor lower bound.
-/
def CanonicalCriticalZeroPairSumRigid : Prop :=
  ∀ T : ℝ,
    ∀ a b c d : ZetaCriticalZeroUpToHeight T,
      a.1.im + b.1.im = c.1.im + d.1.im →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/--
Global zero pair-sum rigidity immediately gives pair-sum rigidity of every
canonical H4 wavelet packet.
-/
theorem criticalZeroPairSumRigid_to_upperPacketRigidity
    (h : CanonicalCriticalZeroPairSumRigid) :
    ∀ Y shell : ℕ,
      (upperFourthWaveletPacket Y shell).PairSumRigid := by
  intro Y shell i j k l hsum
  let e := upperFourthIndexEquivZero Y shell
  have hz :=
    h (2 * upperShellHeight Y shell)
      (e i) (e j) (e k) (e l)
      (by
        simpa [upperFourth_frequency_eq_zero_im] using hsum)
  rcases hz with hz | hz
  · left
    exact ⟨e.injective hz.1, e.injective hz.2⟩
  · right
    exact ⟨e.injective hz.1, e.injective hz.2⟩

/--
The purely qualitative Sidon law removes the exact-collision Dini cost.
No quantitative face-LI is needed for this part.
-/
theorem criticalZeroPairSumRigid_exactCollisionDini_zero
    (h : CanonicalCriticalZeroPairSumRigid) :
    ∀ Y shell : ℕ,
      upperExactCollisionDiniCost Y shell = 0 := by
  intro Y shell
  exact exactCollisionDiniCost_eq_zero_of_rigid
    (criticalZeroPairSumRigid_to_upperPacketRigidity h Y shell)
    pairSumRigidExactCollisionBound

/--
Under the minimal exact-relation Sidon law, the only upper research term left
at the exact receiver scale is nonzero-frequency mixing Dini.
-/
theorem pairSumRigid_and_nonzeroMixingDini_to_exactPairDini
    (hRig : CanonicalCriticalZeroPairSumRigid)
    (hMix : CriticalHighShellNonzeroMixingDiniLaw) :
    CriticalHighShellExactPairDiniLaw := by
  apply rigidity_and_nonzeroMixingDini_to_exactPairDini
    pairSumRigidExactCollisionBound
  · exact ⟨0, fun Y shell _hY _hActive =>
      criticalZeroPairSumRigid_to_upperPacketRigidity hRig Y shell⟩
  · exact hMix

/--
Structured sharp upper donor: qualitative pair-sum rigidity plus exact
nonzero-mixing Dini control.
-/
def PairSumRigidNonzeroMixingDiniDonor : Prop :=
  CanonicalCriticalZeroPairSumRigid ∧
    CriticalHighShellNonzeroMixingDiniLaw

theorem pairSumRigidNonzeroMixingDiniDonor_to_upper :
    PairSumRigidNonzeroMixingDiniDonor →
      CriticalHighShellExactPairDiniLaw := by
  rintro ⟨hRig, hMix⟩
  exact pairSumRigid_and_nonzeroMixingDini_to_exactPairDini hRig hMix

/-- Pair-sum rigidity theoremically supplies the exact-collision Dini law. -/
theorem pairSumRigid_to_exactCollisionDini
    (hRig : CanonicalCriticalZeroPairSumRigid) :
    CriticalHighShellExactCollisionDiniLaw := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro Y J _hY _hActive _hTerminal
  calc
    (∑ shell ∈ Finset.range J,
      upperExactCollisionDiniCost Y shell) = 0 := by
        apply Finset.sum_eq_zero
        intro shell hs
        exact criticalZeroPairSumRigid_exactCollisionDini_zero hRig Y shell
    _ ≤ ε * upperDiniNormalization Y := by
      have hnorm : 0 ≤ upperDiniNormalization Y := by
        unfold upperDiniNormalization
        positivity
      exact mul_nonneg hε.le hnorm

/--
Qualitative pair-sum rigidity plus nonzero-mixing Dini control also supplies
the joint exact/mixing Dini law.
-/
theorem pairSumRigid_and_nonzeroMixingDini_to_exactMixingDini
    (hRig : CanonicalCriticalZeroPairSumRigid)
    (hMix : CriticalHighShellNonzeroMixingDiniLaw) :
    CriticalHighShellExactMixingDiniLaw :=
  collisionDini_and_mixingDini_to_exactMixingDini
    (pairSumRigid_to_exactCollisionDini hRig) hMix

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
