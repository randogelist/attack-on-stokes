import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCorePhaseGeometry_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceKroneckerElementary_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceMassUpper_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Quantitative Kronecker coefficient budget on the thin core carrier. -/
def faceCoreKroneckerCoefficientBudget (η : ℝ) (H : ℕ) : ℕ :=
  faceKroneckerCoefficientBudget η (faceCoreHeight H)

/--
Core-only logarithmic small-divisor law.

Only relations among zeros gamma <= U_H=T_H/(log T_H)^3 are controlled.
The allowed lower-bound scale still uses the full height T_H, making this
strictly weaker than applying the same ELI law at the core height.
-/
def CanonicalFaceCoreKroneckerLogarithmicLI : Prop :=
  ∀ slack : ℕ,
    ∀ η : ℝ, 0 < η → η < (1 / 2 : ℝ) →
      ∃ C : ℝ, 0 < C ∧
        ∃ N₀ : ℕ, ∀ H : ℕ, N₀ ≤ H →
          ∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
            (∀ s,
              Int.natAbs (k s) ≤ faceCoreKroneckerCoefficientBudget η H) →
            (∃ s, k s ≠ 0) →
            C * Real.exp
                (-(Real.rpow (faceHeight H)
                    (1 + faceELIEpsilon slack))) ≤
              |∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
                  (k s : ℝ) * s.1.im|

/--
Literal quantitative Kronecker theorem-port on the core carrier.
-/
def QuantitativeKroneckerFaceCorePort : Prop :=
  ∀ H : ℕ,
    ∀ η gap start : ℝ,
      0 < η →
      η < (1 / 2 : ℝ) →
      0 < gap →
      (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
        (∀ s, Int.natAbs (k s) ≤ faceCoreKroneckerCoefficientBudget η H) →
        (∃ s, k s ≠ 0) →
        gap ≤
          |∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
              (k s : ℝ) * s.1.im|) →
      ∃ t : ℝ,
        start ≤ t ∧
        t ≤ start + 8 * Real.pi / gap ∧
        FaceCorePositiveBoxHit H t (2 * Real.pi * η)

/--
Direct core-only recurrence transport target.

Classical face-core asymptotics pay the unaligned tail; quantitative Kronecker
aligns only the thin core.
-/
def CoreKroneckerLIToPositiveFaceRecurrence : Prop :=
  CriticalZeroCountSupport →
  FaceCoreAsymptotics →
  QuantitativeKroneckerFaceCorePort →
  CanonicalFaceCoreKroneckerLogarithmicLI →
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

/-- Stronger full-carrier logarithmic LI remains a sufficient compatibility donor. -/
def FullFaceLIToCoreFaceLI : Prop :=
  CanonicalFaceKroneckerLogarithmicLI →
    CanonicalFaceCoreKroneckerLogarithmicLI

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
