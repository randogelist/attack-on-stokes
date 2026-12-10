import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceKroneckerLogarithmicLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FacePhaseGeometry_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceMassUpper_uncompiled
import MontgomeryTheoremPackage.Spine.WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.SUB_PACKAGE_MAIN_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Literal theorem-port interface for the quantitative Gonek--Montgomery
Kronecker theorem, specialized to the actual WA07 face carrier.

The small-divisor gap is stated for the unscaled ordinates gamma.  After
lambda=gamma/(2*pi), the theorem's interval length 4/delta becomes
8*pi/gap.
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

/--
Elementary critical-time comparison.

Because
  1 + faceELIEpsilon(slack) < faceTimeExponent(slack),
the quantitative-Kronecker interval exp(T^(1+epsilon_r)) is eventually
shorter than the WA07 critical face block exp(T^faceTimeExponent(r)).
-/
def KroneckerGapFitsFaceBlock : Prop :=
  ∀ slack : ℕ,
    ∀ C : ℝ, 0 < C →
      ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
        8 * Real.pi /
            (C * Real.exp
              (-(Real.rpow (faceHeight H)
                (1 + faceELIEpsilon slack)))) <
          faceBlockY slack H + 2

/-- Elementary phase-tolerance choice from a quadratic face defect bound. -/
def FaceToleranceChoice : Prop :=
  ∀ C ε : ℝ, 0 ≤ C → 0 < ε →
    ∃ η : ℝ,
      0 < η ∧
      η < (1 / 2 : ℝ) ∧
      ((2 * Real.pi * η) ^ 2 / 2) * C ≤ ε

/--
Direct assembly of the logarithmic Kronecker donor into the actual
positive-face recurrence witness.

This theorem bypasses the Gibbs/Bessel pressure layer entirely.
-/
theorem kroneckerLogarithmicLI_to_positiveFaceRecurrence
    (hPort : QuantitativeKroneckerFacePort)
    (hFit : KroneckerGapFitsFaceBlock)
    (hTol : FaceToleranceChoice)
    (hMass : PositiveFaceMassUpper)
    (hLI : CanonicalFaceKroneckerLogarithmicLI) :
    ∀ slack : ℕ,
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t ∈ uIoo
              (positiveFaceRequest slack H).left
              (positiveFaceRequest slack H).right,
            (positiveFaceWeightedPacket H).positiveDefect t ≤
              ε * (faceLogScale H) ^ 2 := by
  intro slack ε hε
  obtain ⟨Cmass, hCmass, Nmass, hMass⟩ := hMass
  obtain ⟨η, hη, hηhalf, hηdef⟩ := hTol Cmass ε hCmass hε
  obtain ⟨Cgap, hCgap, Ngap, hGap⟩ :=
    hLI slack η hη hηhalf
  obtain ⟨Nfit, hFit⟩ := hFit slack Cgap hCgap
  refine ⟨max Nmass (max Ngap Nfit), ?_⟩
  intro H hH hactive
  have hmassH := hMass H ((le_max_left _ _).trans hH)
  have hgapH := hGap H
    ((le_max_left Ngap Nfit).trans ((le_max_right Nmass _).trans hH))
  have hfitH := hFit H
    ((le_max_right Ngap Nfit).trans ((le_max_right Nmass _).trans hH))
  let gap : ℝ :=
    Cgap * Real.exp
      (-(Real.rpow (faceHeight H)
        (1 + faceELIEpsilon slack)))
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    positivity
  let start := (positiveFaceRequest slack H).left
  obtain ⟨t, htleft, htrange, hbox⟩ :=
    hPort H η gap start hη hηhalf hgap_pos (by
      intro k hk hknz
      dsimp [gap]
      exact hgapH k hk hknz)
  have hright :
      t < (positiveFaceRequest slack H).right := by
    have hlen :
        (positiveFaceRequest slack H).right -
          (positiveFaceRequest slack H).left =
        faceBlockY slack H + 2 := by
      rfl
    have hstep :
        8 * Real.pi / gap <
          (positiveFaceRequest slack H).right -
            (positiveFaceRequest slack H).left := by
      dsimp [gap] at hfitH ⊢
      simpa [hlen] using hfitH
    linarith
  have htopen :
      t ∈ uIoo (positiveFaceRequest slack H).left
          (positiveFaceRequest slack H).right := by
    rw [uIoo_of_lt (positiveFaceRequest slack H).left_lt_right]
    exact ⟨lt_of_lt_of_le
      (by
        have hwidth : 0 < 8 * Real.pi / gap := by positivity
        linarith)
      htleft, hright⟩
  refine ⟨t, htopen, ?_⟩
  have hdefect :=
    (positiveFaceWeightedPacket H).positiveDefect_le_of_faceBoxHit
      (by positivity : 0 ≤ 2 * Real.pi * η) hbox
  calc
    (positiveFaceWeightedPacket H).positiveDefect t
      ≤ ((2 * Real.pi * η) ^ 2 / 2) *
          (positiveFaceWeightedPacket H).mass := hdefect
    _ ≤ ((2 * Real.pi * η) ^ 2 / 2) *
          (Cmass * (faceLogScale H) ^ 2) := by
            exact mul_le_mul_of_nonneg_left hmassH (by positivity)
    _ = (((2 * Real.pi * η) ^ 2 / 2) * Cmass) *
          (faceLogScale H) ^ 2 := by ring
    _ ≤ ε * (faceLogScale H) ^ 2 :=
      mul_le_mul_of_nonneg_right hηdef (sq_nonneg _)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage


/--
Collapsed face closure: only the logarithmic zero small-divisor law remains
conjectural.  The mass bound and critical-time fit are theoremic from the
classical zero-count support and elementary asymptotics.
-/
theorem kroneckerFaceClosure_from_classicalSupport
    (hPort : QuantitativeKroneckerFacePort)
    (Z : CriticalZeroCountSupport)
    (hLI : CanonicalFaceKroneckerLogarithmicLI) :
    ∀ slack : ℕ,
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t ∈ uIoo
              (positiveFaceRequest slack H).left
              (positiveFaceRequest slack H).right,
            (positiveFaceWeightedPacket H).positiveDefect t ≤
              ε * (faceLogScale H) ^ 2 := by
  exact kroneckerLogarithmicLI_to_positiveFaceRecurrence
    hPort
    kroneckerGapFitsFaceBlock
    faceToleranceChoice
    (criticalZeroSupport_to_positiveFaceMassUpper Z)
    hLI


/-- The collapsed logarithmic-Kronecker route supplies the exact WA05 node. -/
theorem kroneckerFaceClosure_to_WA05
    (hPort : QuantitativeKroneckerFacePort)
    (Z : CriticalZeroCountSupport)
    (hLI : CanonicalFaceKroneckerLogarithmicLI) :
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds := by
  exact kroneckerFaceClosure_from_classicalSupport hPort Z hLI
