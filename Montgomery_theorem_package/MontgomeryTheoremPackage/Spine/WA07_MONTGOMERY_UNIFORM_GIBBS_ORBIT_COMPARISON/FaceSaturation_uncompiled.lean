import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.SectorProjections_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PressureReceivers_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

def faceLogScale (H : ℕ) : ℝ :=
  1 + |Real.log (faceHeight H)|

/--
Deterministic full-torus saturation target at the critical T/log T tilt.

This is not a research WA. It is intended to follow from the classical
multiplicity-aware zero count, reciprocal-zero mass asymptotic, I0>=1, and
the large-argument I0 lower bound.
-/
def FaceTorusSaturation : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      faceTilt H *
          ((positiveFaceWeightedPacket H).mass -
            ε * (faceLogScale H) ^ 2) ≤
        (positiveFaceRequest 0 H).torusPressure

/-- Torus pressure is independent of the time-block slack. -/
theorem positiveFace_torusPressure_slack_independent
    (slack H : ℕ) :
    (positiveFaceRequest slack H).torusPressure =
      (positiveFaceRequest 0 H).torusPressure := by
  rfl

/--
A face-pressure comparison plus deterministic torus saturation yields an
actual small positive-face defect at the correct fixed-slack time scale.
-/
theorem facePressureLaw_to_smallDefect
    (hSat : FaceTorusSaturation)
    (hFace : CanonicalPositiveFacePressureLaw) :
    ∀ ε : ℝ, 0 < ε →
      ∀ slack : ℕ,
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t ∈ uIoo (positiveFaceRequest slack H).left
              (positiveFaceRequest slack H).right,
            (positiveFaceWeightedPacket H).positiveDefect t ≤
              2 * ε * (faceLogScale H) ^ 2 := by
  intro ε hε slack
  obtain ⟨Ns, hNs⟩ := hSat ε hε
  obtain ⟨Np, hNp⟩ := hFace ε hε slack
  refine ⟨max Ns Np, ?_⟩
  intro H hH hactive
  have hs := hNs H ((le_max_left Ns Np).trans hH)
  have hp := hNp H ((le_max_right Ns Np).trans hH) hactive
  have hp' :
      (positiveFaceRequest slack H).torusPressure -
          (positiveFaceRequest slack H).blockPressure ≤
        ε * (positiveFaceRequest slack H).scale := by
    simpa [MontgomeryCriticalFamily.directionalPressureLoss,
      canonicalMontgomeryCriticalFamily, canonicalRequest] using hp
  rw [positiveFace_torusPressure_slack_independent slack H] at hp'
  have hscale :
      (positiveFaceRequest slack H).scale =
        faceTilt H * (faceLogScale H) ^ 2 := by
    rfl
  rw [hscale] at hp'
  have hblock :
      faceTilt H *
          ((positiveFaceWeightedPacket H).mass -
            2 * ε * (faceLogScale H) ^ 2) ≤
        (positiveFaceRequest slack H).blockPressure := by
    linarith
  exact positiveFace_exists_defect_le slack H hblock

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
