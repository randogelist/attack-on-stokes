import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthDoubleLog_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Low-zero normalization attached to one log-time block.

For the starting shell h_0 ~ log Y this is asymptotic to
  (log log Y)^2,
which is the raw numerator scale corresponding to the sharp triple-log
normalization.
-/
def upperDiniNormalization (Y : ℕ) : ℝ :=
  (upperFourthLogWeight Y 0) ^ 2

/--
Exact Dini-type research law for the signed centered pair-sum layer.

The function b(Y,j) is a nonnegative fourth-root envelope.  On every active
shell its fourth power controls the centered pair energy after the natural
1/h factor is removed.

The only global requirement is that, up to the first inactive shell, the
dyadic b-sum is o(upperDiniNormalization Y).  This is the exact scale consumed
by WA04 after local p=4 reproduction.
-/
def CriticalHighShellCenteredPairSumDiniLaw : Prop :=
  ∃ b : ℕ → ℕ → ℝ,
    (∀ Y shell, 0 ≤ b Y shell) ∧
    (∀ Y shell,
      upperFourthActive Y shell →
      upperFourthCenteredPairSumEnergy Y shell ≤
        (b Y shell) ^ 4 / (1 + upperShellHeight Y shell)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ Y J : ℕ,
        N ≤ Y →
        (∀ shell : ℕ, shell < J → upperFourthActive Y shell) →
        ¬ upperFourthActive Y J →
        (∑ shell ∈ Finset.range J, b Y shell) ≤
          ε * upperDiniNormalization Y)

/--
The active shell set has a finite terminal index.

This is deterministic from h_j=2^j log(Y+2) and the finite terminal height.
-/
def UpperFourthTerminalIndexExists : Prop :=
  ∀ Y : ℕ,
    ∃ J : ℕ,
      (∀ shell : ℕ, shell < J → upperFourthActive Y shell) ∧
      ¬ upperFourthActive Y J

/--
Theoremic receiver target from the exact Dini pair-sum law to the literal
actual WA04 tail.

Square-mass/Wick absorption, local Fourier reproduction, existence of the
terminal shell index, and the RH terminal comparison are deterministic or
classical theorem-port layers.
-/
def DiniPairSumToActualWA04Port
    (hRH : RiemannHypothesis) : Prop :=
  CriticalZeroCountSupport →
  CriticalHighShellSquareMassLaw →
  UpperFourthTerminalIndexExists →
  CriticalHighShellCenteredPairSumDiniLaw →
    WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.Holds
      actualPrimeCountingProfile

/--
The clean double-log law is a stronger explicit donor for the Dini law.
This implication is a deterministic integral-test theorem target.
-/
def DoubleLogImpliesDini : Prop :=
  CriticalHighShellCenteredPairSumDoubleLogLaw →
    CriticalHighShellCenteredPairSumDiniLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
