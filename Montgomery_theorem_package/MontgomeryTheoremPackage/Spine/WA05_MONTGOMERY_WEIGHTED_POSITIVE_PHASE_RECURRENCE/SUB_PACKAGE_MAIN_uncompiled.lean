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

/-- Compatibility name for the exact WA05 interface. -/
abbrev WA_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE : Prop :=
  Holds

end WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE
end Spine
end MontgomeryTheoremPackage
