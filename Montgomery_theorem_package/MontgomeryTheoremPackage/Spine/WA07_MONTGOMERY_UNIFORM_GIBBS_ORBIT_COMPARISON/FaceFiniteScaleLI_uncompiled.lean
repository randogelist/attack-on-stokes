import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceEffectiveLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceSaturation_uncompiled
import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Finite-scale coefficient budget for the positive-face Kronecker problem.

Using sqrt(N(T)) is deliberately much weaker than Lamzouri's full N(T)
coefficient budget, while still large enough for a slowly shrinking phase box.
-/
def faceFiniteScaleCoefficientBudget (T : ℝ) : ℕ :=
  Nat.sqrt (criticalZeroCoordinateCount T)

/--
Finite-scale small-divisor condition tailored to the WA07 positive face.

Compared with CanonicalEffectiveLI, the integer coefficients are restricted
from N(T) down to sqrt(N(T)).  The same exponential gap scale is retained.
-/
def CanonicalFaceFiniteScaleLI : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ T : ℝ, 2 ≤ T →
        ∀ k : ZetaCriticalZeroUpToHeight T → ℤ,
          (∀ s, Int.natAbs (k s) ≤ faceFiniteScaleCoefficientBudget T) →
          (∃ s, k s ≠ 0) →
          C * Real.exp (-(T ^ (1 + ε))) ≤
            |∑ s : ZetaCriticalZeroUpToHeight T,
                (k s : ℝ) * s.1.im|

/-- Full Lamzouri ELI theoremically implies the weaker finite-scale donor. -/
theorem effectiveLI_implies_faceFiniteScaleLI
    (hELI : CanonicalEffectiveLI) :
    CanonicalFaceFiniteScaleLI := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := hELI ε hε
  refine ⟨C, hC, ?_⟩
  intro T hT k hk hknz
  apply h T hT k
  · intro s
    exact (hk s).trans (Nat.sqrt_le_self _)
  · exact hknz


/--
One slack-specific small-divisor condition.  The exponent is fixed strictly
below the available face-time exponent and the coefficient budget is only
sqrt(N(T)).
-/
def CanonicalFaceSlackFiniteScaleLI : Prop :=
  ∀ slack : ℕ,
    ∃ C : ℝ, 0 < C ∧
      ∀ T : ℝ, 2 ≤ T →
        ∀ k : ZetaCriticalZeroUpToHeight T → ℤ,
          (∀ s, Int.natAbs (k s) ≤ faceFiniteScaleCoefficientBudget T) →
          (∃ s, k s ≠ 0) →
          C * Real.exp (-(T ^ (1 + faceELIEpsilon slack))) ≤
            |∑ s : ZetaCriticalZeroUpToHeight T,
                (k s : ℝ) * s.1.im|

/-- The all-epsilon finite-scale condition implies the weaker slack law. -/
theorem faceFiniteScaleLI_implies_slackFiniteScaleLI
    (h : CanonicalFaceFiniteScaleLI) :
    CanonicalFaceSlackFiniteScaleLI := by
  intro slack
  exact h (faceELIEpsilon slack) (faceELIEpsilon_pos slack)

/-- Full Lamzouri ELI therefore also implies the slack-indexed donor. -/
theorem effectiveLI_implies_faceSlackFiniteScaleLI
    (h : CanonicalEffectiveLI) :
    CanonicalFaceSlackFiniteScaleLI :=
  faceFiniteScaleLI_implies_slackFiniteScaleLI
    (effectiveLI_implies_faceFiniteScaleLI h)

/--
Direct quantitative-Kronecker transport target from the weaker slack law.

This bypasses a full independent-model MGF comparison and asks only for the
actual small-defect witness consumed by WA05.
-/
def SlackFiniteScaleLIToPositiveFaceRecurrence : Prop :=
  CanonicalFaceSlackFiniteScaleLI →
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
A direct quantitative-Kronecker transport is the intended replacement for the
stronger MGF/ELI route.

The target is the actual positive-face recurrence witness, not a full
independent-model moment generating function comparison.
-/
def FiniteScaleLIToPositiveFaceRecurrence : Prop :=
  CanonicalFaceFiniteScaleLI →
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

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
