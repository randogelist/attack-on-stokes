import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellPairSumEnergy_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceKroneckerLogarithmicLI_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Sidon-type rigidity of the positive-frequency coordinates of one finite packet:
the only exact pair-sum equalities are permutation matches.
-/
def FinitePhasePacket.PairSumRigid (P : FinitePhasePacket) : Prop :=
  ∀ i j k l : Fin P.n,
    P.frequency i + P.frequency j =
      P.frequency k + P.frequency l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)

/-- Exact-collision part of the ordered-pair Gram energy. -/
def upperFourthExactPairCollisionEnergy (Y shell : ℕ) : ℝ :=
  ∑ P : UpperFourthPair Y shell,
    ∑ Q : UpperFourthPair Y shell,
      if upperFourthPairFrequency Y shell P =
          upperFourthPairFrequency Y shell Q then
        upperFourthPairWeight Y shell P *
          upperFourthPairWeight Y shell Q
      else 0

/-- Nonzero-frequency remainder of the pair-sum Gram energy. -/
def upperFourthNonzeroPairMixingEnergy (Y shell : ℕ) : ℝ :=
  ∑ P : UpperFourthPair Y shell,
    ∑ Q : UpperFourthPair Y shell,
      if upperFourthPairFrequency Y shell P =
          upperFourthPairFrequency Y shell Q then
        0
      else
        upperFourthPairWeight Y shell P *
          upperFourthPairWeight Y shell Q *
          (upperFourthCellKernel Y
            (upperFourthPairFrequency Y shell P -
              upperFourthPairFrequency Y shell Q)).re

/-- Exact algebraic split into collision and nonzero-frequency mixing pieces. -/
def PairEnergyExactMixingSplit : Prop :=
  ∀ Y shell : ℕ,
    upperFourthPairSumGramEnergy Y shell =
      upperFourthExactPairCollisionEnergy Y shell +
        upperFourthNonzeroPairMixingEnergy Y shell

/-- The exact/mixing decomposition is finite algebra. -/
theorem pairEnergyExactMixingSplit :
    PairEnergyExactMixingSplit := by
  intro Y shell
  unfold upperFourthPairSumGramEnergy
    upperFourthExactPairCollisionEnergy
    upperFourthNonzeroPairMixingEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro P _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro Q _
  by_cases h :
      upperFourthPairFrequency Y shell P =
        upperFourthPairFrequency Y shell Q
  · simp [h]
    have hk :
        upperFourthCellKernel Y
          (upperFourthPairFrequency Y shell P -
            upperFourthPairFrequency Y shell Q) = 1 := by
      rw [h]
      simp [upperFourthCellKernel]
    rw [hk]
    norm_num
  · simp [h]

/--
Finite combinatorial target: under pair-sum rigidity, exact collisions are
bounded by the safe complex Wick model 2 V^2.

In fact the exact value is 2 V^2 - sum_i a_i^4.
-/
def PairSumRigidExactCollisionBound : Prop :=
  ∀ Y shell : ℕ,
    (upperFourthWaveletPacket Y shell).PairSumRigid →
    upperFourthExactPairCollisionEnergy Y shell ≤
      upperFourthPairSumWickUpper Y shell

/--
Elementary coefficient-budget fact needed to reuse the face small-divisor law
for exact four-zero relations.
-/
def KroneckerLogBudgetContainsTwo : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < (1 / 2 : ℝ) ∧
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      2 ≤ faceKroneckerCoefficientBudget η (faceHeight H)

/--
Cross-sector bridge target.

The logarithmic face small-divisor law implies eventual pair-sum rigidity for
every actual upper fourth-wavelet packet.  The proof embeds its finite zero
carrier into a sufficiently high face carrier and applies the small-divisor
law to the coefficient vector (+1,+1,-1,-1), after cancellations.
-/
def KroneckerFaceLIToUpperPairSumRigidity : Prop :=
  CanonicalFaceKroneckerLogarithmicLI →
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      (upperFourthWaveletPacket Y shell).PairSumRigid

/--
With pair-sum rigidity, the upper H4 research term can be reduced from the
whole centered pair-sum energy to the nonzero-frequency mixing energy.
-/
def CriticalHighShellNonzeroPairMixingLawAt (η : ℝ) : Prop :=
  0 < η ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        upperFourthNonzeroPairMixingEnergy Y shell ≤
          C /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell) (4 + η))

def CriticalHighShellNonzeroPairMixingFlexibleLaw : Prop :=
  ∃ η : ℝ, CriticalHighShellNonzeroPairMixingLawAt η

/--
Once exact collisions are rigid/Wick-bounded, only the nonzero-frequency
mixing law is needed for the original centered pair-sum law.
-/
theorem nonzeroMixing_to_centeredPairSum
    (hExact : PairSumRigidExactCollisionBound)
    (hRig :
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        (upperFourthWaveletPacket Y shell).PairSumRigid)
    {η : ℝ}
    (hMix : CriticalHighShellNonzeroPairMixingLawAt η) :
    CriticalHighShellCenteredPairSumLawAt η := by
  rcases hMix with ⟨hη, C, hC, Nm, hMix⟩
  rcases hRig with ⟨Nr, hRig⟩
  refine ⟨hη, C, hC, max Nm Nr, ?_⟩
  intro Y shell hY hActive
  have hm := hMix Y shell ((le_max_left Nm Nr).trans hY) hActive
  have hr := hRig Y shell ((le_max_right Nm Nr).trans hY) hActive
  have he := hExact Y shell hr
  have hs := pairEnergyExactMixingSplit Y shell
  unfold upperFourthCenteredPairSumEnergy
  rw [hs]
  linarith

/--
Cross-sector consequence: if the logarithmic face small-divisor law supplies
pair-sum rigidity, then the active upper research input may be reduced to the
nonzero-frequency mixing law.
-/
theorem faceLI_and_nonzeroMixing_to_centeredPairSum
    (hBridge : KroneckerFaceLIToUpperPairSumRigidity)
    (hExact : PairSumRigidExactCollisionBound)
    (hFace : CanonicalFaceKroneckerLogarithmicLI)
    {η : ℝ}
    (hMix : CriticalHighShellNonzeroPairMixingLawAt η) :
    CriticalHighShellCenteredPairSumLawAt η :=
  nonzeroMixing_to_centeredPairSum hExact (hBridge hFace) hMix

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
