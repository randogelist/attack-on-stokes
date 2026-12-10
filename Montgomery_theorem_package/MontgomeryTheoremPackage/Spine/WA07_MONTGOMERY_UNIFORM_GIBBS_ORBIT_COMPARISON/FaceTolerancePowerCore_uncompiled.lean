import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreAIH_uncompiled
import MontgomeryTheoremPackage.Spine.WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.SUB_PACKAGE_MAIN_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Tolerance-adapted power core U=T^(1-delta).

For each fixed requested phase-defect tolerance, delta may be chosen
proportionally small but fixed.  The zero dimension then drops by the
polynomial factor T^(-delta).
-/
def facePowerCoreHeight (δ : ℝ) (H : ℕ) : ℝ :=
  Real.rpow (faceHeight H) (1 - δ)

/-- Admissible power-core loss parameter. -/
def FacePowerCoreSlack (δ : ℝ) : Prop :=
  0 < δ ∧ δ < 1 / 2

/--
Reciprocal-mass tail law for one fixed power core.

Riemann--von Mangoldt plus partial summation gives the asymptotic tail
fraction 1-(1-delta)^2 = 2delta-delta^2.
-/
def FacePowerCoreTailLaw : Prop :=
  ∀ δ : ℝ, FacePowerCoreSlack δ →
    ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
        let T := faceHeight H
        let U := facePowerCoreHeight δ H
        2 * ∑ s : ZetaCriticalZeroUpToHeight T,
              if U < s.1.im then
                (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im
              else 0
          ≤ ((2 * δ - δ ^ 2) / (2 * Real.pi) + η) *
              (1 + |Real.log T|) ^ 2

/--
Tolerance-adapted character AIH at the power core.

For every requested final defect epsilon, one may select a fixed delta>0
small enough that the omitted reciprocal mass costs at most epsilon/2.
Only the remaining core ordinates must satisfy the character-AIH law.
-/
def CanonicalFaceTolerancePowerCoreAIH : Prop :=
  ∀ slack : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, FacePowerCoreSlack δ ∧
        (2 * δ - δ ^ 2) / Real.pi < ε / 4 ∧
        ∀ H₀ : ℕ,
          ∃ H : ℕ, H₀ ≤ H ∧
            2 ≤ facePowerCoreHeight δ H ∧
            let U := facePowerCoreHeight δ H
            let Y := faceBlockY slack H
            ∀ k : ℕ, k ≤ criticalZeroCoordinateCount U →
              ∀ zero : Fin k → ZetaCriticalZeroUpToHeight U,
                ∀ sign : Fin k → Bool,
                  ¬ SignedTupleBalanced zero sign →
                    ‖⨍ t in (1 : ℝ)..Y,
                        Complex.exp
                          (Complex.I *
                            (((signedTupleFrequency zero sign) * t : ℝ) : ℂ))‖
                      ≤ Real.rpow Y (-2 / 3 : ℝ)

/--
Safe arithmetic provider using Lamzouri-style ELI only on the power core.

For fixed epsilon this uses at most N(T^(1-delta_epsilon)) coordinates, a
polynomially smaller system than the full zero family.
-/
def CanonicalFaceTolerancePowerCoreELI : Prop :=
  ∀ slack : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, FacePowerCoreSlack δ ∧
        (2 * δ - δ ^ 2) / Real.pi < ε / 4 ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ H₀ : ℕ,
            ∃ H : ℕ, H₀ ≤ H ∧
              2 ≤ facePowerCoreHeight δ H ∧
              ∀ k :
                  ZetaCriticalZeroUpToHeight
                    (facePowerCoreHeight δ H) → ℤ,
                (∀ s, Int.natAbs (k s) ≤
                  criticalZeroCoordinateCount
                    (facePowerCoreHeight δ H)) →
                (∃ s, k s ≠ 0) →
                C * Real.exp
                    (-(Real.rpow (facePowerCoreHeight δ H)
                        (1 + faceELIEpsilon slack))) ≤
                  |∑ s :
                      ZetaCriticalZeroUpToHeight
                        (facePowerCoreHeight δ H),
                      (k s : ℝ) * s.1.im|

/--
Tolerance-power ELI to tolerance-power AIH is the same finite character
reduction as in the profile route, now on a fixed-power core selected after
epsilon is known.
-/
def TolerancePowerELIToAIH : Prop :=
  CanonicalFaceTolerancePowerCoreELI →
    CanonicalFaceTolerancePowerCoreAIH

/--
Direct literature/theorem-port target from tolerance-adapted AIH to the
minimal cofinal WA05 interface.
-/
def TolerancePowerAIHToWA05 : Prop :=
  FacePowerCoreTailLaw →
  CanonicalFaceTolerancePowerCoreAIH →
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.CofinalHolds

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
