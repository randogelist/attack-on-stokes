import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenBoundedLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCorePhaseGeometry_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceMassUpper_uncompiled

set_option autoImplicit false
noncomputable section

open Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Elementary fixed-M choice target.

For any quadratic face-mass constant and requested defect, one fixed integer
M makes Chen's weighted approximation error sufficiently small.
-/
def ChenFixedBudgetChoice : Prop :=
  ∀ C ε : ℝ, 0 ≤ C → 0 < ε →
    ∃ M : ℕ, 1 ≤ M ∧
      faceChenFixedBudgetError M * C ≤ ε / 4

/--
Classical entropy/localization comparison for one fixed M and one fixed face
slack.  The zero count is evaluated on the thin core U=T/(log T)^3.

After inserting the small-divisor gap Cgap*exp(-T^(1+epsilon_r)), the Chen
localization term fits into one full face-block length.
-/
def ChenLocalizationFitsFaceBlock : Prop :=
  ∀ Z : CriticalZeroCountSupport,
    ∀ slack M : ℕ, 1 ≤ M →
      ∀ Cgap : ℝ, 0 < Cgap →
        ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
            (Real.pi ^ 3 / 2) * Z.Cmass.max 1 *
                ((M : ℝ) ^
                  (criticalZeroCoordinateCount (faceCoreHeight H))) /
                (faceBlockY slack H *
                  (Cgap * Real.exp
                    (-(Real.rpow (faceHeight H)
                      (1 + faceELIEpsilon slack)))))
              ≤ ε / 4

/--
Collapsed fixed-budget Chen receiver.

Research input is only the bounded compatible small-divisor law.  The
quantitative Chen theorem and localization asymptotic are theorem-port support.
-/
theorem chenBoundedCompatible_to_positiveFaceRecurrence
    (Z : CriticalZeroCountSupport)
    (hAsym : FaceCoreAsymptotics)
    (hPort : QuantitativeChenFaceCoreCompatiblePort)
    (hBudgetChoice : ChenFixedBudgetChoice)
    (hFits : ChenLocalizationFitsFaceBlock)
    (hLaw : CanonicalFaceCoreBoundedCompatibleSmallDivisor) :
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
  obtain ⟨Cmass, hCmass, Nm, hMass⟩ :=
    criticalZeroSupport_to_positiveFaceMassUpper Z
  obtain ⟨M, hM, hMerr⟩ :=
    hBudgetChoice Cmass ε hCmass hε
  obtain ⟨Cgap, hCgap, Ng, hLawH⟩ := hLaw slack M hM
  obtain ⟨Nloc, hLoc⟩ := hFits Z slack M hM Cgap hCgap ε hε
  obtain ⟨Ntail, hTail⟩ := hAsym.1 (ε / 4) (by linarith)
  refine ⟨max Nm (max Ng (max Nloc Ntail)), ?_⟩
  intro H hH hActive
  have hm : Nm ≤ H := (le_max_left Nm _).trans hH
  have hg : Ng ≤ H :=
    (le_max_left Ng (max Nloc Ntail)).trans
      ((le_max_right Nm _).trans hH)
  have hl : Nloc ≤ H :=
    (le_max_left Nloc Ntail).trans
      ((le_max_right Ng _).trans
        ((le_max_right Nm _).trans hH))
  have ht : Ntail ≤ H :=
    (le_max_right Nloc Ntail).trans
      ((le_max_right Ng _).trans
        ((le_max_right Nm _).trans hH))
  obtain ⟨hCompat, hGap⟩ := hLawH H hg
  let gap : ℝ :=
    Cgap * Real.exp
      (-(Real.rpow (faceHeight H)
        (1 + faceELIEpsilon slack)))
  have hgapPos : 0 < gap := by
    dsimp [gap]
    positivity
  let start : ℝ := faceBlockY slack H - (1 / 2 : ℝ)
  let L : ℝ := faceBlockY slack H
  have hL : 0 < L := by
    dsimp [L, faceBlockY]
    positivity
  obtain ⟨t, hstart, hend, hcore⟩ :=
    hPort H M hM gap start L hgapPos hL hCompat (by
      intro k hk hnonzero
      dsimp [gap]
      exact hGap k hk hnonzero)
  have hleft : (positiveFaceRequest slack H).left < t := by
    change faceBlockY slack H - 1 < t
    dsimp [start] at hstart
    linarith
  have hright : t < (positiveFaceRequest slack H).right := by
    change t < 2 * faceBlockY slack H + 1
    dsimp [start, L] at hend
    linarith
  have hfullMass := hMass H hm
  have hcoreMass :
      faceCoreMass H ≤ Cmass * (faceLogScale H) ^ 2 :=
    (faceCoreMass_le_fullMass H).trans hfullMass
  have hloc := hLoc H hl
  have hCmax : Cmass ≤ max Cmass 1 := le_max_left _ _
  have hloc' :
      (Real.pi ^ 3 / 2) * Cmass *
          ((M : ℝ) ^
            (criticalZeroCoordinateCount (faceCoreHeight H))) /
          (faceBlockY slack H * gap) ≤ ε / 4 := by
    have hnon :
        0 ≤ (Real.pi ^ 3 / 2) *
          ((M : ℝ) ^
            (criticalZeroCoordinateCount (faceCoreHeight H))) /
          (faceBlockY slack H * gap) := by positivity
    have hscale := mul_le_mul_of_nonneg_right hCmax hnon
    dsimp [gap] at hloc ⊢
    nlinarith
  have hcoreDef :
      faceCorePositiveDefect H t ≤
        (ε / 2) * (faceLogScale H) ^ 2 := by
    calc
      faceCorePositiveDefect H t
        ≤ faceChenFixedBudgetError M * faceCoreMass H +
          (Real.pi ^ 3 / 2) * faceCoreMass H *
            ((M : ℝ) ^
              (criticalZeroCoordinateCount (faceCoreHeight H))) /
            (L * gap) := hcore
      _ ≤
        faceChenFixedBudgetError M *
            (Cmass * (faceLogScale H) ^ 2) +
          (Real.pi ^ 3 / 2) *
            (Cmass * (faceLogScale H) ^ 2) *
            ((M : ℝ) ^
              (criticalZeroCoordinateCount (faceCoreHeight H))) /
            (L * gap) := by
          gcongr
      _ ≤ (ε / 4) * (faceLogScale H) ^ 2 +
          (ε / 4) * (faceLogScale H) ^ 2 := by
        constructor
        · exact mul_le_mul_of_nonneg_right hMerr (sq_nonneg _)
        · dsimp [L]
          calc
            (Real.pi ^ 3 / 2) *
                (Cmass * (faceLogScale H) ^ 2) *
                ((M : ℝ) ^
                  (criticalZeroCoordinateCount (faceCoreHeight H))) /
                (faceBlockY slack H * gap)
              = ((Real.pi ^ 3 / 2) * Cmass *
                  ((M : ℝ) ^
                    (criticalZeroCoordinateCount (faceCoreHeight H))) /
                  (faceBlockY slack H * gap)) *
                    (faceLogScale H) ^ 2 := by ring
            _ ≤ (ε / 4) * (faceLogScale H) ^ 2 :=
              mul_le_mul_of_nonneg_right hloc' (sq_nonneg _)
      _ = (ε / 2) * (faceLogScale H) ^ 2 := by ring
  have htailMass :
      (positiveFaceWeightedPacket H).mass - faceCoreMass H ≤
        (ε / 4) * (faceLogScale H) ^ 2 :=
    hTail H ht
  have htailDef :
      faceTailPositiveDefect H t ≤
        (ε / 2) * (faceLogScale H) ^ 2 := by
    exact (faceTailPositiveDefect_le H t).trans
      (by
        have hx := mul_le_mul_of_nonneg_left htailMass
          (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith)
  refine ⟨t, ⟨hleft, hright⟩, ?_⟩
  rw [positiveDefect_eq_core_add_tail]
  linarith

/-- Exact WA05 output of the fixed-budget Chen route. -/
theorem chenBoundedCompatible_to_WA05
    (Z : CriticalZeroCountSupport)
    (hAsym : FaceCoreAsymptotics)
    (hPort : QuantitativeChenFaceCoreCompatiblePort)
    (hBudgetChoice : ChenFixedBudgetChoice)
    (hFits : ChenLocalizationFitsFaceBlock)
    (hLaw : CanonicalFaceCoreBoundedCompatibleSmallDivisor) :
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds :=
  chenBoundedCompatible_to_positiveFaceRecurrence
    Z hAsym hPort hBudgetChoice hFits hLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
