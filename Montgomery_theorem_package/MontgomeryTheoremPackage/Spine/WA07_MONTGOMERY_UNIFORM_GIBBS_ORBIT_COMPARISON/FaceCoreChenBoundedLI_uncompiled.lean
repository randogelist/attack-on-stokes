import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreCompatibleKronecker_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreClassicalBridge_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Fixed coefficient budget, independent of the number of core zeros. -/
def FaceCoreModeWithinFixedBudget
    (M : ℕ) {H : ℕ}
    (k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ) : Prop :=
  ∀ s, Int.natAbs (k s) ≤ M

/--
Target-compatible bounded-coefficient small-divisor law on the thin core.

For every fixed coefficient budget M, exact bounded relations are allowed when
they respect the quarter-phase target.  Only genuinely nonzero bounded linear
forms require the exponential lower bound.

This is strictly weaker than the logarithmic Kronecker law, whose coefficient
budget grows like log N(U).
-/
def CanonicalFaceCoreBoundedCompatibleSmallDivisor : Prop :=
  ∀ slack : ℕ,
    ∀ M : ℕ, 1 ≤ M →
      ∃ C : ℝ, 0 < C ∧
        ∃ N₀ : ℕ, ∀ H : ℕ, N₀ ≤ H →
          (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
            FaceCoreModeWithinFixedBudget M k →
            FaceCoreQuarterCompatible k) ∧
          (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
            FaceCoreModeWithinFixedBudget M k →
            faceCoreLinearForm H k ≠ 0 →
            C * Real.exp
                (-(Real.rpow (faceHeight H)
                    (1 + faceELIEpsilon slack))) ≤
              |faceCoreLinearForm H k|)

/--
Rescaling factor used to convert Chen's mod-one linear forms back to the
absolute real zero-linear-form gap.

The harmless +1 factors make the bound positive before entering the asymptotic
range.  With core ordinates <= U, coefficient budget M and D core coordinates,
all scaled bounded linear forms have absolute value < 1/2.
-/
def faceCoreChenScale (M H : ℕ) : ℝ :=
  1 /
    (16 * Real.pi * (M + 1 : ℝ) *
      (criticalZeroCoordinateCount (faceCoreHeight H) + 1 : ℝ) *
      (faceCoreHeight H + 1))

/-- Fixed-M Fourier error appearing in Chen's weighted l2 theorem. -/
def faceChenFixedBudgetError (M : ℕ) : ℝ :=
  (Real.pi ^ 2 / 2) *
    (Real.sin (Real.pi / (2 * ((M : ℝ) + 1)))) ^ 2

/--
Specialized extended Chen theorem-port for the thin face core.

For fixed M, target-compatible exact relations are allowed.  If every
genuinely nonzero bounded linear form has gap >= gap, then every sufficiently
long translated interval contains a core phase point whose weighted positive
defect is bounded by the fixed-M approximation error plus the localization
term.

The localization cost is written after undoing the frequency rescaling:
with lambda_gamma=sigma*gamma/(2*pi), a search interval of original length L
has scaled length L/sigma and dual gap sigma*gap/(2*pi), hence their product
is L*gap/(2*pi).  Multiplying Chen's weighted squared-distance bound by the
phase-defect factor 2*pi^2 gives the explicit pi^3/2 coefficient below.
-/
def QuantitativeChenFaceCoreCompatiblePort : Prop :=
  ∀ H M : ℕ,
    1 ≤ M →
    ∀ gap start L : ℝ,
      0 < gap →
      0 < L →
      (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
        FaceCoreModeWithinFixedBudget M k →
        FaceCoreQuarterCompatible k) →
      (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
        FaceCoreModeWithinFixedBudget M k →
        faceCoreLinearForm H k ≠ 0 →
        gap ≤ |faceCoreLinearForm H k|) →
      ∃ t : ℝ,
        start ≤ t ∧ t ≤ start + L ∧
        faceCorePositiveDefect H t ≤
          faceChenFixedBudgetError M * faceCoreMass H +
          (Real.pi ^ 3 / 2) * faceCoreMass H *
            ((M : ℝ) ^
              (criticalZeroCoordinateCount (faceCoreHeight H))) /
            (L * gap)

/--
Direct face-recurrence target from the fixed-budget Chen route.

For each requested normalized defect epsilon one chooses one fixed M(epsilon),
then takes L large enough to absorb the M^N localization term.  Since
N(U)=O(T/log^2 T), log(M^N)=O(T/log^2 T), which fits inside every fixed-slack
critical horizon exp(T^(1+1/(r+1))).
-/
def ChenBoundedSmallDivisorToPositiveFaceRecurrence : Prop :=
  CriticalZeroCountSupport →
  FaceCoreAsymptotics →
  QuantitativeChenFaceCoreCompatiblePort →
  CanonicalFaceCoreBoundedCompatibleSmallDivisor →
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
The stronger logarithmic compatible law implies the fixed-budget law once its
growing cutoff eventually dominates each fixed M.  This comparison is a
classical growth theorem-port and not a new arithmetic input.
-/
def LogarithmicCompatibleImpliesBoundedCompatible : Prop :=
  CanonicalFaceCoreCompatibleKroneckerLaw →
    CanonicalFaceCoreBoundedCompatibleSmallDivisor

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
