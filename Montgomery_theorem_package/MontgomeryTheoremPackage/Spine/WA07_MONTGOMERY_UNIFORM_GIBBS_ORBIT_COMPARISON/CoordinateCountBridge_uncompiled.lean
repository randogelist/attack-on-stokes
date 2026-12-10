import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualRHBridge_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceEffectiveLI_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
The number of distinct critical-line zero coordinates is bounded by the
multiplicity-weighted critical zero count.

No simplicity assumption is used: every actual zero has analytic multiplicity
at least one.
-/
theorem criticalZeroCoordinateCount_le_criticalZeroCount (T : ℝ) :
    criticalZeroCoordinateCount T ≤ criticalZeroCount T := by
  unfold criticalZeroCoordinateCount criticalZeroCount
  calc
    Fintype.card (ZetaCriticalZeroUpToHeight T)
        = ∑ _s : ZetaCriticalZeroUpToHeight T, 1 := by simp
    _ ≤ ∑ s : ZetaCriticalZeroUpToHeight T,
          analyticOrderNatAt riemannZeta s.1 := by
      exact Finset.sum_le_sum fun s _ =>
        zetaCriticalZero_multiplicity_pos s
    _ = _ := rfl

/-- Real-cast form of the same distinct-versus-multiplicity comparison. -/
theorem criticalZeroCoordinateCount_cast_le_criticalZeroCount (T : ℝ) :
    (criticalZeroCoordinateCount T : ℝ) ≤
      (criticalZeroCount T : ℝ) := by
  exact_mod_cast criticalZeroCoordinateCount_le_criticalZeroCount T

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
