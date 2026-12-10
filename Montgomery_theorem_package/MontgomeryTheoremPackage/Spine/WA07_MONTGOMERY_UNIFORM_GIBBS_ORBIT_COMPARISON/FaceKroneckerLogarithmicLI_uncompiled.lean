import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceFiniteScaleLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceSlackArithmetic_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
The exact finite coefficient cutoff appearing in the quantitative
Gonek--Montgomery Kronecker theorem, with N replaced by the harmless N+2.

For a fixed phase tolerance eta this is only O_eta(log N(T)).
-/
def faceKroneckerCoefficientBudget (η T : ℝ) : ℕ :=
  Nat.ceil
    (η⁻¹ *
      Real.log
        (((criticalZeroCoordinateCount T : ℝ) + 2) / η))

/--
Minimal small-divisor law matched to the quantitative Kronecker theorem.

For each fixed face slack and each fixed phase tolerance eta, quantitative
lower bounds are required only for integer relations whose coefficients are
bounded by O_eta(log N(T)).
-/
def CanonicalFaceKroneckerLogarithmicLI : Prop :=
  ∀ slack : ℕ,
    ∀ η : ℝ, 0 < η → η < (1 / 2 : ℝ) →
      ∃ C : ℝ, 0 < C ∧
        ∃ N₀ : ℕ, ∀ H : ℕ, N₀ ≤ H →
          ∀ k : ZetaCriticalZeroUpToHeight (faceHeight H) → ℤ,
            (∀ s,
              Int.natAbs (k s) ≤
                faceKroneckerCoefficientBudget η (faceHeight H)) →
            (∃ s, k s ≠ 0) →
            C * Real.exp
                (-(Real.rpow (faceHeight H)
                    (1 + faceELIEpsilon slack))) ≤
              |∑ s : ZetaCriticalZeroUpToHeight (faceHeight H),
                  (k s : ℝ) * s.1.im|

/--
The exact direct transport target from the logarithmic small-divisor law to
the positive-face recurrence witness.

The intended proof is a literal port of the quantitative Kronecker theorem:
after scaling ordinates by 2*pi, take target phase 3/4 mod 1 and phase
tolerance eta.  The theorem provides a hit in every interval of length
4/delta, where delta is the minimum relevant nonzero linear form.
-/
def KroneckerLogarithmicLIToPositiveFaceRecurrence : Prop :=
  CanonicalFaceKroneckerLogarithmicLI →
    ∀ slack : ℕ,
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t ∈ uIoo
              (positiveFaceRequest slack H).left
              (positiveFaceRequest slack H).right,
            (positiveFaceWeightedPacket H).positiveDefect t ≤
              ε * (faceLogScale H) ^ 2

/--
A theorem-port comparison target: the older square-root coefficient budget
eventually dominates the logarithmic Kronecker budget for every fixed eta.

This follows from the classical Riemann--von Mangoldt growth
N(T) ~ T log T and is not a new Montgomery research input.
-/
def LogarithmicBudgetBelowSquareRoot : Prop :=
  ∀ η : ℝ, 0 < η → η < (1 / 2 : ℝ) →
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      faceKroneckerCoefficientBudget η (faceHeight H) ≤
        faceFiniteScaleCoefficientBudget (faceHeight H)

/--
Once the classical budget comparison is ported, the stronger slack
finite-scale LI supplies the logarithmic Kronecker donor.
-/
theorem slackFiniteScaleLI_to_kroneckerLogarithmicLI
    (hLI : CanonicalFaceSlackFiniteScaleLI)
    (hBudget : LogarithmicBudgetBelowSquareRoot) :
    CanonicalFaceKroneckerLogarithmicLI := by
  intro slack η hη hηhalf
  obtain ⟨C, hC, hgap⟩ := hLI slack
  obtain ⟨N, hN⟩ := hBudget η hη hηhalf
  refine ⟨C, hC, N, ?_⟩
  intro H hH k hk hknz
  apply hgap (faceHeight H)
  · unfold faceHeight
    positivity
  · intro s
    exact (hk s).trans (hN H hH)
  · exact hknz

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
