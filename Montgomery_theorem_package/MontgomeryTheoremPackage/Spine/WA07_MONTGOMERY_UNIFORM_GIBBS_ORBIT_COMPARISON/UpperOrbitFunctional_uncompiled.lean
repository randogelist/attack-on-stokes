import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.OrbitFunctionalCore_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellPairSumEnergy_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Coordinate basis mode on the torus of one finite packet. -/
def basisMode (P : FinitePhasePacket) (i : Fin P.n) : FourierMode P :=
  fun j => if j = i then 1 else 0

/-- Integer mode attached to one ordered pair difference P-Q. -/
def upperFourthPairDifferenceMode
    (Y shell : ℕ)
    (P Q : UpperFourthPair Y shell) :
    FourierMode (upperFourthWaveletPacket Y shell) :=
  fun i =>
    (basisMode (upperFourthWaveletPacket Y shell) P.1 i)
      + (basisMode (upperFourthWaveletPacket Y shell) P.2 i)
      - (basisMode (upperFourthWaveletPacket Y shell) Q.1 i)
      - (basisMode (upperFourthWaveletPacket Y shell) Q.2 i)

/-- The induced orbit frequency is exactly the pair-sum difference. -/
theorem upperFourthPairDifferenceMode_frequency
    (Y shell : ℕ)
    (P Q : UpperFourthPair Y shell) :
    (upperFourthWaveletPacket Y shell).modeFrequency
        (upperFourthPairDifferenceMode Y shell P Q)
      =
    upperFourthPairFrequency Y shell P -
      upperFourthPairFrequency Y shell Q := by
  unfold FinitePhasePacket.modeFrequency
    upperFourthPairDifferenceMode basisMode
    upperFourthPairFrequency
  simp only [Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one,
    Int.cast_zero]
  simp
  ring

/-- Finite index type of ordered pair-pairs. -/
abbrev UpperFourthPairPair (Y shell : ℕ) :=
  UpperFourthPair Y shell × UpperFourthPair Y shell

/--
Exact finite Fourier test whose actual block average is the complex pair-sum
Gram energy.
-/
noncomputable def upperFourthOrbitTest
    (Y shell : ℕ) : FiniteOrbitTest := by
  let e := Fintype.equivFin (UpperFourthPairPair Y shell)
  exact
    { packet := upperFourthWaveletPacket Y shell
      termCount := Fintype.card (UpperFourthPairPair Y shell)
      mode := fun j =>
        let R := e.symm j
        upperFourthPairDifferenceMode Y shell R.1 R.2
      coefficient := fun j =>
        let R := e.symm j
        ((upperFourthPairWeight Y shell R.1 *
          upperFourthPairWeight Y shell R.2 : ℝ) : ℂ) }

/--
The full-torus average of the H4 test is the exact independent-phase fourth
moment of the positive-frequency complex wavelet.
-/
def upperFourthExactTorusFourth (Y shell : ℕ) : ℝ :=
  (upperFourthOrbitTest Y shell).torusAverage.re

/-- Exact orbit-functional connected discrepancy for the H4 packet. -/
def upperFourthOrbitConnectedError (Y shell : ℕ) : ℝ :=
  ((upperFourthOrbitTest Y shell).discrepancy
      (upperBlockY Y - 2) (upperBlockY Y + 2)).re

/--
Optimized upper orbit-functional law: any positive logarithmic reserve above
the local-reproduction threshold.
-/
def CriticalHighShellOrbitFunctionalLawAt (η : ℝ) : Prop :=
  0 < η ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        upperFourthOrbitConnectedError Y shell ≤
          C /
            ((1 + upperShellHeight Y shell) *
              Real.rpow (upperFourthLogWeight Y shell) (4 + η))

def CriticalHighShellOrbitFunctionalFlexibleLaw : Prop :=
  ∃ η : ℝ, CriticalHighShellOrbitFunctionalLawAt η

/--
Finite theorem target: the block average of the orbit test equals the literal
complex pair-sum Gram energy.
-/
def UpperOrbitTestBlockIdentity : Prop :=
  ∀ Y shell : ℕ,
    ((upperFourthOrbitTest Y shell).blockAverage
        (upperBlockY Y - 2) (upperBlockY Y + 2)).re
      =
    upperFourthPairSumGramEnergy Y shell

/--
Finite theorem target: the exact torus fourth differs from the safe complex
Wick upper 2V^2 only by a nonnegative diagonal correction.  Hence controlling
the exact orbit discrepancy controls the existing centered pair-sum law after
a theoremic coefficient-fourth absorption.
-/
def UpperTorusFourthWickComparison : Prop :=
  ∀ Y shell : ℕ,
    upperFourthExactTorusFourth Y shell ≤
      upperFourthPairSumWickUpper Y shell

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
