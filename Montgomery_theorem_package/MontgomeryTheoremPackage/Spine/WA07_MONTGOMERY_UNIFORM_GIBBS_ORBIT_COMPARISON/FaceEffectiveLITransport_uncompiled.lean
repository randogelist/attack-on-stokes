import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceEffectiveLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceSlackArithmetic_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.SectorProjections_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Positive-face pressure comparison at one fixed critical-time slack. -/
def FaceMGFComparisonAt (slack : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ H : ℕ,
      N ≤ H →
      positiveFaceActive H →
      canonicalMontgomeryCriticalFamily.directionalPressureLoss
          (.positiveFace slack H) ≤
        ε * (positiveFaceRequest slack H).scale

/-- The canonical face pressure law is exactly the family of fixed-slack laws. -/
theorem positiveFacePressureLaw_iff_fixedSlack :
    CanonicalPositiveFacePressureLaw ↔
      ∀ slack : ℕ, FaceMGFComparisonAt slack := by
  rfl

/--
Exact literature-port target for Lamzouri's ELI moment-generating-function
argument, specialized to the literal WA07 zero carrier, Fejer taper, tilt and
fixed-slack schedule.

This is an implication to prove from the published argument; it is not an
extra semantic root.
-/
def EffectiveLIToFaceMGF : Prop :=
  CanonicalEffectiveLI →
    ∀ slack : ℕ, FaceMGFComparisonAt slack

/-- Once the literature-port target is supplied, the face pressure law follows. -/
theorem effectiveLITransport_to_facePressure
    (hTransport : EffectiveLIToFaceMGF)
    (hELI : CanonicalEffectiveLI) :
    CanonicalPositiveFacePressureLaw := by
  rw [positiveFacePressureLaw_iff_fixedSlack]
  exact hTransport hELI

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
