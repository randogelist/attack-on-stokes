import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceSaturation_uncompiled

set_option autoImplicit false
noncomputable section

open Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE

open WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Exact retained positive-face recurrence interface.

For every fixed critical-time slack and every requested normalized defect,
all sufficiently large face heights admit an actual block time realizing that
defect.  This preserves the phase witness needed by cubic sign transfer.
-/
def Holds : Prop :=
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
Wider, optimized WA05 witness interface.

The lower endpoint sqrt(Y) is enough to force the same critical logarithmic
time exponent, while the upper endpoint 2Y+1 contains both the historical
translated-block witness and the central-prefix witnesses produced by the
Lamzouri large-deviation argument.
-/
def OptimizedHolds : Prop :=
  ∀ slack : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ H : ℕ,
        N ≤ H →
        positiveFaceActive H →
        ∃ t : ℝ,
          Real.sqrt (faceBlockY slack H) < t ∧
          t < 2 * faceBlockY slack H + 1 ∧
          (positiveFaceWeightedPacket H).positiveDefect t ≤
            ε * (faceLogScale H) ^ 2

/-- Optimized public semantic name; the historical `Holds` remains source-compatible. -/
abbrev WA_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE_OPTIMIZED : Prop :=
  OptimizedHolds

/-- Compatibility name for the exact WA05 interface. -/
abbrev WA_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE : Prop :=
  Holds

end WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE
end Spine
end MontgomeryTheoremPackage
