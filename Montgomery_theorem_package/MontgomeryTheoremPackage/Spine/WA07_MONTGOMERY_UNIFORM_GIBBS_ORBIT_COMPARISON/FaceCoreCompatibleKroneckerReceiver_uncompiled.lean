import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreCompatibleKronecker_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreKroneckerReceiver_uncompiled

set_option autoImplicit false
noncomputable section

open Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Target-compatible thin-core Kronecker receiver.

Exact core relations are allowed when they respect the quarter-phase target.
Only nonzero orbit frequencies need the quantitative gap.
-/
theorem compatibleCoreKronecker_to_positiveFaceRecurrence
    (Z : CriticalZeroCountSupport)
    (hAsym : FaceCoreAsymptotics)
    (hPort : QuantitativeKroneckerFaceCoreCompatiblePort)
    (hLaw : CanonicalFaceCoreCompatibleKroneckerLaw) :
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
  obtain ⟨η, hη, hηhalf, hηcost⟩ :=
    faceToleranceChoice Cmass (ε / 2) hCmass (by linarith)
  obtain ⟨Cgap, hCgap, Ng, hLawH⟩ := hLaw slack η hη hηhalf
  obtain ⟨Nfit, hFit⟩ :=
    kroneckerGapFitsFaceBlock_strong slack Cgap hCgap
  obtain ⟨Ntail, hTail⟩ := hAsym.1 (ε / 4) (by linarith)
  refine ⟨max Nm (max Ng (max Nfit Ntail)), ?_⟩
  intro H hH hActive
  have hm : Nm ≤ H := (le_max_left Nm _).trans hH
  have hg : Ng ≤ H :=
    (le_max_left Ng (max Nfit Ntail)).trans
      ((le_max_right Nm _).trans hH)
  have hf : Nfit ≤ H :=
    (le_max_left Nfit Ntail).trans
      ((le_max_right Ng _).trans
        ((le_max_right Nm _).trans hH))
  have ht : Ntail ≤ H :=
    (le_max_right Nfit Ntail).trans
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
  let start := faceBlockY slack H - (1 / 2 : ℝ)
  obtain ⟨t, hstart, hend, hbox⟩ :=
    hPort H η gap start hη hηhalf hgapPos
      hCompat (by
        intro k hk hnonzero
        dsimp [gap]
        exact hGap k hk hnonzero)
  have hcost : 8 * Real.pi / gap < faceBlockY slack H := by
    dsimp [gap]
    exact hFit H hf
  have hleft : (positiveFaceRequest slack H).left < t := by
    change faceBlockY slack H - 1 < t
    dsimp [start] at hstart
    linarith
  have hright : t < (positiveFaceRequest slack H).right := by
    change t < 2 * faceBlockY slack H + 1
    dsimp [start] at hend
    linarith
  have hfullMass := hMass H hm
  have hcoreMass :
      faceCoreMass H ≤ Cmass * (faceLogScale H) ^ 2 :=
    (faceCoreMass_le_fullMass H).trans hfullMass
  have hcoreDef :
      faceCorePositiveDefect H t ≤
        (ε / 2) * (faceLogScale H) ^ 2 := by
    have hc := faceCorePositiveDefect_le_of_boxHit H
      (by positivity : 0 ≤ 2 * Real.pi * η) hbox
    have hmul :
        (((2 * Real.pi * η) ^ 2 / 2) * faceCoreMass H) ≤
          (ε / 2) * (faceLogScale H) ^ 2 := by
      calc
        _ ≤ ((2 * Real.pi * η) ^ 2 / 2) *
            (Cmass * (faceLogScale H) ^ 2) :=
          mul_le_mul_of_nonneg_left hcoreMass (by positivity)
        _ = ((((2 * Real.pi * η) ^ 2 / 2) * Cmass) *
            (faceLogScale H) ^ 2) := by ring
        _ ≤ (ε / 2) * (faceLogScale H) ^ 2 :=
          mul_le_mul_of_nonneg_right hηcost (sq_nonneg _)
    exact hc.trans hmul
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

/-- Exact WA05 facade for the compatible thin-core route. -/
theorem compatibleCoreKronecker_to_WA05
    (Z : CriticalZeroCountSupport)
    (hAsym : FaceCoreAsymptotics)
    (hPort : QuantitativeKroneckerFaceCoreCompatiblePort)
    (hLaw : CanonicalFaceCoreCompatibleKroneckerLaw) :
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds :=
  compatibleCoreKronecker_to_positiveFaceRecurrence
    Z hAsym hPort hLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
