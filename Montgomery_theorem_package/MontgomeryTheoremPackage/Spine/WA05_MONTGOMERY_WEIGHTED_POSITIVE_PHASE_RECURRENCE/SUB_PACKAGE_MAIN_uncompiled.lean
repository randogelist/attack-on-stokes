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

/--
Minimal cofinal WA05 interface.

The downstream Montgomery recurrence needs only arbitrarily large face heights,
not a witness at every sufficiently large height.
-/
def CofinalHolds : Prop :=
  ∀ slack : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∀ H₀ : ℕ,
        ∃ H : ℕ, H₀ ≤ H ∧ positiveFaceActive H ∧
          ∃ t : ℝ,
            Real.sqrt (faceBlockY slack H) < t ∧
            t < 2 * faceBlockY slack H + 1 ∧
            (positiveFaceWeightedPacket H).positiveDefect t ≤
              ε * (faceLogScale H) ^ 2

/-- Every all-large-height optimized witness law supplies the cofinal law. -/
theorem optimizedHolds_to_cofinal
    (h : OptimizedHolds) :
    CofinalHolds := by
  intro slack ε hε H₀
  obtain ⟨N, hN⟩ := h slack ε hε
  let H := max N H₀
  have hHN : N ≤ H := le_max_left _ _
  have hH₀ : H₀ ≤ H := le_max_right _ _
  have hActive : positiveFaceActive (max H 2) := by
    unfold positiveFaceActive
    omega
  obtain ⟨t, htlo, hthi, hdef⟩ :=
    hN (max H 2) (hHN.trans (le_max_left _ _)) hActive
  refine ⟨max H 2, hH₀.trans (le_max_left _ _), hActive, t,
    htlo, hthi, hdef⟩

/-- Active semantic WA05 name. -/
abbrev WA_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE_COFINAL : Prop :=
  CofinalHolds

/-- Optimized public semantic name; the historical `Holds` remains source-compatible. -/
abbrev WA_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE_OPTIMIZED : Prop :=
  OptimizedHolds

/-- Compatibility name for the exact WA05 interface. -/
abbrev WA_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE : Prop :=
  Holds

end WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE
end Spine
end MontgomeryTheoremPackage
