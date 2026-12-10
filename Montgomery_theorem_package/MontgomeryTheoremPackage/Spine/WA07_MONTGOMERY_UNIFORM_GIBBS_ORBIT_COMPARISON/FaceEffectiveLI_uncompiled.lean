import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Number of distinct actual critical-line zero coordinates up to height T. -/
noncomputable def criticalZeroCoordinateCount (T : ℝ) : ℕ :=
  Fintype.card (ZetaCriticalZeroUpToHeight T)

/--
Literal actual-zero version of Lamzouri's Effective LI conjecture.

Under RH this is the relevant positive-zero ordinate family. The integer
coefficient budget is the full zero-coordinate count N(T), exactly as in
Lamzouri's Conjecture 1.1.
-/
def CanonicalEffectiveLI : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ T : ℝ, 2 ≤ T →
        ∀ k : ZetaCriticalZeroUpToHeight T → ℤ,
          (∀ s, Int.natAbs (k s) ≤ criticalZeroCoordinateCount T) →
          (∃ s, k s ≠ 0) →
          C * Real.exp (-(T ^ (1 + ε))) ≤
            |∑ s : ZetaCriticalZeroUpToHeight T,
                (k s : ℝ) * s.1.im|

/-- Stronger Lang-Waldschmidt-scale variant; not the active WA07 donor. -/
def CanonicalStrongEffectiveLI : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ T : ℝ, 2 ≤ T →
        ∀ k : ZetaCriticalZeroUpToHeight T → ℤ,
          (∀ s, Int.natAbs (k s) ≤ criticalZeroCoordinateCount T) →
          (∃ s, k s ≠ 0) →
          C * Real.exp
              (-((1 + ε) / (2 * Real.pi)) * T * (Real.log T) ^ 2) ≤
            |∑ s : ZetaCriticalZeroUpToHeight T,
                (k s : ℝ) * s.1.im|

/-- The active arithmetic donor for the positive-face sector. -/
def ActiveFaceArithmeticDonor : Prop :=
  CanonicalEffectiveLI

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
