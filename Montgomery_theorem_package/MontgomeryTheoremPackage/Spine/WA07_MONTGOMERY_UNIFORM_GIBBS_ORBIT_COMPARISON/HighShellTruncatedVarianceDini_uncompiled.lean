import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthDini_uncompiled
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Large-value local L2 energy of one canonical bandlimited wavelet shell.

The indicator is strict: only points where |D_h| exceeds the selected
threshold are charged.
-/
noncomputable def upperShellLargeValueEnergy
    (Y shell : ℕ) (λ : ℝ) : ℝ :=
  ⨍ t in (upperBlockY Y - 2)..(upperBlockY Y + 2),
    if λ < |(upperFourthWaveletPacket Y shell).signal t| then
      |(upperFourthWaveletPacket Y shell).signal t| ^ 2
    else 0

/--
Exact Dini-type truncated-variance research law.

For each shell choose:
  λ(Y,j) : pointwise small-value cutoff;
  e(Y,j) : square-root large-value energy budget.

The large-value L2 mass is at most e^2/h.  The local reproduction receiver
then gives shell supremum O(λ+e), so the only global requirement is the exact
WA04-scale Dini condition
  sum_j (λ+e) = o((log H)^2).
-/
def CriticalHighShellTruncatedVarianceDiniLaw : Prop :=
  ∃ λ e : ℕ → ℕ → ℝ,
    (∀ Y shell, 0 ≤ λ Y shell) ∧
    (∀ Y shell, 0 ≤ e Y shell) ∧
    (∀ Y shell,
      upperFourthActive Y shell →
      upperShellLargeValueEnergy Y shell (λ Y shell) ≤
        (e Y shell) ^ 2 / (1 + upperShellHeight Y shell)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ Y J : ℕ,
        N ≤ Y →
        (∀ shell : ℕ, shell < J → upperFourthActive Y shell) →
        ¬ upperFourthActive Y J →
        (∑ shell ∈ Finset.range J,
          (λ Y shell + e Y shell)) ≤
            ε * upperDiniNormalization Y)

/--
Deterministic local reproduction target in truncated-variance form.

This is the literal bandlimited convolution inequality from Li_106:
small values cost λ, large values cost sqrt(h times truncated L2 energy).
-/
def TruncatedVarianceLocalReproductionPort : Prop :=
  ∀ λ : ℕ → ℕ → ℝ,
    ∀ e : ℕ → ℕ → ℝ,
      (∀ Y shell, 0 ≤ λ Y shell) →
      (∀ Y shell, 0 ≤ e Y shell) →
      (∀ Y shell,
        upperFourthActive Y shell →
        upperShellLargeValueEnergy Y shell (λ Y shell) ≤
          (e Y shell) ^ 2 / (1 + upperShellHeight Y shell)) →
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ N : ℕ, ∀ Y shell : ℕ,
          N ≤ Y →
          upperFourthActive Y shell →
          ∀ t : ℝ,
            upperBlockY Y - 1 ≤ t →
            t ≤ upperBlockY Y + 1 →
            |(upperFourthWaveletPacket Y shell).signal t| ≤
              C * (λ Y shell + e Y shell) +
              C / (1 + upperShellHeight Y shell) ^ 2

/--
Actual WA04 receiver from the exact truncated-variance Dini law.

The remaining inputs are deterministic/classical:
  local reproduction,
  terminal shell existence,
  RH terminal smoothing/explicit-formula comparison.
-/
def TruncatedVarianceDiniToActualWA04Port
    (hRH : RiemannHypothesis) : Prop :=
  CriticalZeroCountSupport →
  TruncatedVarianceLocalReproductionPort →
  UpperFourthTerminalIndexExists →
  CriticalHighShellTruncatedVarianceDiniLaw →
    WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.Holds
      actualPrimeCountingProfile

/--
Full fourth-moment Dini law on the same canonical wavelet grid.
This is stronger than the truncated-variance law.
-/
def CriticalHighShellFourthMomentDiniLaw : Prop :=
  ∃ b : ℕ → ℕ → ℝ,
    (∀ Y shell, 0 ≤ b Y shell) ∧
    (∀ Y shell,
      upperFourthActive Y shell →
      upperShellFourthMoment Y shell ≤
        (b Y shell) ^ 4 / (1 + upperShellHeight Y shell)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ Y J : ℕ,
        N ≤ Y →
        (∀ shell : ℕ, shell < J → upperFourthActive Y shell) →
        ¬ upperFourthActive Y J →
        (∑ shell ∈ Finset.range J, b Y shell) ≤
          ε * upperDiniNormalization Y)

/--
Pointwise large-value inequality used to pass from fourth moments to truncated
variance.
-/
theorem largeValueSquare_le_fourth_div
    {x λ : ℝ} (hλ : 0 < λ) :
    (if λ < |x| then |x| ^ 2 else 0) ≤
      |x| ^ 4 / λ ^ 2 := by
  by_cases hx : λ < |x|
  · rw [if_pos hx]
    have hλ2 : 0 < λ ^ 2 := sq_pos_of_pos hλ
    apply (le_div_iff₀ hλ2).2
    have hs : λ ^ 2 ≤ |x| ^ 2 :=
      pow_le_pow_left₀ hλ.le hx.le 2
    nlinarith [sq_nonneg |x|]
  · rw [if_neg hx]
    positivity

/--
A fourth-moment Dini envelope theoremically supplies a truncated-variance
Dini envelope.

Use λ=b+h^(-2), e=b.  The positive floor makes λ nonzero; λ≥b makes the
large-value L2 energy at most b^2/h.  The h^(-2) dyadic floor is absolutely
summable and negligible relative to the WA04 normalization.
-/
def FourthMomentDiniImpliesTruncatedVarianceDini : Prop :=
  CriticalHighShellFourthMomentDiniLaw →
    CriticalHighShellTruncatedVarianceDiniLaw

/--
Fourth-moment Dini control is a stronger donor for the truncated-variance law.

This implication is deterministic: on the set |D_h|>λ,
  |D_h|^2 <= λ^(-2)|D_h|^4.
A harmless h^(-2) floor can be added to λ to avoid a zero threshold.
-/
def FourthDiniImpliesTruncatedVarianceDini : Prop :=
  CriticalHighShellCenteredPairSumDiniLaw →
    CriticalHighShellSquareMassLaw →
    CriticalHighShellTruncatedVarianceDiniLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
