import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceKroneckerLogarithmicLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FacePhaseGeometry_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceMassUpper_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Literal theorem-port interface for the quantitative Gonek--Montgomery
Kronecker theorem, specialized to the actual WA07 face carrier.
-/
def QuantitativeKroneckerFacePort : Prop :=
  ∀ H : ℕ,
    ∀ η gap start : ℝ,
      0 < η →
      η < (1 / 2 : ℝ) →
      0 < gap →
      (∀ k : ZetaCriticalZeroUpToHeight (faceHeight H) → ℤ,
        (∀ s,
          Int.natAbs (k s) ≤
            faceKroneckerCoefficientBudget η (faceHeight H)) →
        (∃ s, k s ≠ 0) →
        gap ≤
          |∑ s : ZetaCriticalZeroUpToHeight (faceHeight H),
              (k s : ℝ) * s.1.im|) →
      ∃ t : ℝ,
        start ≤ t ∧
        t ≤ start + 8 * Real.pi / gap ∧
        (positiveFaceWeightedPacket H).PositiveFaceBoxHit
          t (2 * Real.pi * η)

/-- Elementary critical-time comparison contract. -/
def KroneckerGapFitsFaceBlock : Prop :=
  ∀ slack : ℕ,
    ∀ C : ℝ, 0 < C →
      ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
        8 * Real.pi /
            (C * Real.exp
              (-(Real.rpow (faceHeight H)
                (1 + faceELIEpsilon slack)))) <
          faceBlockY slack H + 2

/-- Elementary phase-tolerance choice contract. -/
def FaceToleranceChoice : Prop :=
  ∀ C ε : ℝ, 0 ≤ C → 0 < ε →
    ∃ η : ℝ,
      0 < η ∧
      η < (1 / 2 : ℝ) ∧
      ((2 * Real.pi * η) ^ 2 / 2) * C ≤ ε

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
