import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceFiniteScaleLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Core height for the direct positive-face Kronecker route.

Use U=T*exp(-sqrt(log T)). Then

  log U = log T - sqrt(log T),

so the discarded reciprocal-zero mass is only O((log T)^(3/2))=o(log^2 T),
while the number of core coordinates is smaller by the stretched-log factor
exp(-sqrt(log T)).
-/
def faceCoreHeight (H : ℕ) : ℝ :=
  faceHeight H /
    Real.exp (Real.sqrt (Real.log (faceHeight H)))

/--
Only logarithmically growing integer coefficients are requested on the core
zero set.  This is much weaker than the full N(T) coefficient budget in ELI.
-/
def faceCoreCoefficientBudget (H : ℕ) : ℕ :=
  Nat.ceil (1 + |Real.log (faceHeight H)|)

/-- Weighted positive-face mass contributed by zeros in the core range. -/
noncomputable def positiveFaceCoreMass (H : ℕ) : ℝ :=
  ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
    (analyticOrderNatAt riemannZeta s.1 : ℝ) *
      (2 * (1 - s.1.im / faceHeight H) / s.1.im)

/-- The omitted positive-face reciprocal mass. -/
noncomputable def positiveFaceTailMass (H : ℕ) : ℝ :=
  (positiveFaceWeightedPacket H).mass - positiveFaceCoreMass H

/-- Positive-face defect restricted to the core zero set. -/
noncomputable def positiveFaceCoreDefect (H : ℕ) (t : ℝ) : ℝ :=
  ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
    ((analyticOrderNatAt riemannZeta s.1 : ℝ) *
      (2 * (1 - s.1.im / faceHeight H) / s.1.im)) *
      (1 + Real.sin (s.1.im * t))

/--
Classical reciprocal-zero tail estimate required by the core truncation.

This is a Riemann--von Mangoldt/partial-summation theorem-port target, not a
new Montgomery research hypothesis.
-/
def FaceCoreTailMassNegligible : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      positiveFaceTailMass H ≤
        ε * (faceLogScale H) ^ 2

/--
Exact finite inclusion/defect bridge target.

Every full positive-face term outside the core contributes at most twice its
weight because 0 <= 1+sin(theta) <= 2.
-/
def FaceCoreToFullDefectBridge : Prop :=
  ∀ H : ℕ, ∀ t : ℝ,
    (positiveFaceWeightedPacket H).positiveDefect t ≤
      positiveFaceCoreDefect H t + 2 * positiveFaceTailMass H

/--
Core small-divisor law tailored to one fixed critical-time slack.

Only zeros up to U=T*exp(-sqrt(log T)) and coefficients of size O(log T)
occur.
The gap exponent is evaluated at the smaller core height U.
-/
def CanonicalFaceCoreLogarithmicLI : Prop :=
  ∀ slack : ℕ,
    ∃ C : ℝ, 0 < C ∧
      ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
        ∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
          (∀ s, Int.natAbs (k s) ≤ faceCoreCoefficientBudget H) →
          (∃ s, k s ≠ 0) →
          C * Real.exp
              (-(Real.rpow (faceCoreHeight H)
                  (1 + faceELIEpsilon slack))) ≤
            |∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
                (k s : ℝ) * s.1.im|

/--
Direct core Kronecker phase-hit target.

This is the only nontrivial transport needed after the core small-divisor law;
it asks only for the weighted core defect, not an independent-model MGF.
-/
def CoreLogarithmicLIToCorePhaseHit : Prop :=
  CanonicalFaceCoreLogarithmicLI →
    ∀ slack : ℕ,
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t ∈ uIoo
              (positiveFaceRequest slack H).left
              (positiveFaceRequest slack H).right,
            positiveFaceCoreDefect H t ≤
              ε * (faceLogScale H) ^ 2

/--
Core phase hit plus negligible tail gives the full positive-face recurrence.
-/
def CorePhaseHitToPositiveFaceRecurrence : Prop :=
  FaceCoreTailMassNegligible →
  FaceCoreToFullDefectBridge →
  (∀ slack : ℕ,
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t ∈ uIoo
              (positiveFaceRequest slack H).left
              (positiveFaceRequest slack H).right,
            positiveFaceCoreDefect H t ≤
              ε * (faceLogScale H) ^ 2) →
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
