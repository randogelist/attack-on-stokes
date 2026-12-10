import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreDiagonalEntropyGap_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CofinalSlackPrimeReceivers_uncompiled

set_option autoImplicit false
noncomputable section

open Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Height-cofinal face recurrence.

For each lower slack threshold and requested defect one selects one larger
slack.  At that slack, witnesses are required only at arbitrarily large
heights, not at every sufficiently large height.
-/
def CofinalHeightPositiveFaceRecurrence : Prop :=
  ∀ slack₀ : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∃ slack : ℕ, slack₀ ≤ slack ∧
        ∀ H₀ : ℕ,
          ∃ H : ℕ, H₀ ≤ H ∧ positiveFaceActive H ∧
            ∃ t ∈ uIoo
                (positiveFaceRequest slack H).left
                (positiveFaceRequest slack H).right,
              (positiveFaceWeightedPacket H).positiveDefect t ≤
                ε * (faceLogScale H) ^ 2

/-- Eventual-height recurrence implies the weaker cofinal-height form. -/
theorem cofinalSlackRecurrence_to_cofinalHeight
    (h : CofinalSlackPositiveFaceRecurrence) :
    CofinalHeightPositiveFaceRecurrence := by
  intro slack₀ ε hε
  obtain ⟨slack, hslack, N, hN⟩ := h slack₀ ε hε
  refine ⟨slack, hslack, ?_⟩
  intro H₀
  let H := max (max N H₀) 2
  have hN' : N ≤ H := (le_max_left N H₀).trans (le_max_left _ _)
  have hH₀ : H₀ ≤ H :=
    (le_max_right N H₀).trans (le_max_left _ _)
  have hActive : positiveFaceActive H := by
    unfold positiveFaceActive
    exact le_max_right _ _
  obtain ⟨t, ht, hdef⟩ := hN H hN' hActive
  exact ⟨H, hH₀, hActive, t, ht, hdef⟩

/--
Exact height-cofinal entropy-gap law.

For each lower slack and finite-budget threshold choose one larger slack and
one larger finite budget.  Then for every requested localization accuracy and
every starting height, one later height admits:
  * quarter-compatible exact bounded relations;
  * a positive gap for every nonzero bounded form;
  * the Chen entropy ratio below the requested accuracy.

No eventual-in-H small-divisor theorem is required.
-/
def CanonicalFaceCoreCofinalEntropyGap : Prop :=
  ∀ slack₀ M₀ : ℕ,
    1 ≤ M₀ →
      ∃ slack : ℕ, slack₀ ≤ slack ∧
        ∃ M : ℕ, M₀ ≤ M ∧
          ∀ η : ℝ, 0 < η →
            ∀ H₀ : ℕ,
              ∃ H : ℕ, H₀ ≤ H ∧
                ∃ gap : ℝ, 0 < gap ∧
                  (∀ k :
                      ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
                    FaceCoreModeWithinFixedBudget M k →
                    FaceCoreQuarterCompatible k) ∧
                  (∀ k :
                      ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
                    FaceCoreModeWithinFixedBudget M k →
                    faceCoreLinearForm H k ≠ 0 →
                    gap ≤ |faceCoreLinearForm H k|) ∧
                  ((M : ℝ) ^
                      (criticalZeroCoordinateCount (faceCoreHeight H))) /
                      (faceBlockY slack H * gap) ≤ η

/-- Eventual entropy-gap control implies the height-cofinal law. -/
theorem diagonalEntropyGap_to_cofinalEntropyGap
    (h : CanonicalFaceCoreDiagonalEntropyGap) :
    CanonicalFaceCoreCofinalEntropyGap := by
  intro slack₀ M₀ hM₀
  obtain ⟨slack, hslack, M, hM, gap, hGapData, hRatio⟩ :=
    h slack₀ M₀ hM₀
  obtain ⟨Ng, hGapH⟩ := hGapData
  refine ⟨slack, hslack, M, hM, ?_⟩
  intro η hη H₀
  obtain ⟨Nr, hNr⟩ := hRatio η hη
  let H := max H₀ (max Ng Nr)
  have hH₀ : H₀ ≤ H := le_max_left _ _
  have hg : Ng ≤ H :=
    (le_max_left Ng Nr).trans (le_max_right H₀ _)
  have hr : Nr ≤ H :=
    (le_max_right Ng Nr).trans (le_max_right H₀ _)
  obtain ⟨hgap, hCompat, hForms⟩ := hGapH H hg
  exact ⟨H, hH₀, gap H, hgap, hCompat, hForms, hNr H hr⟩

/--
Chen receiver from the height-cofinal entropy-gap law.
-/
theorem chenCofinalEntropyGap_to_positiveFaceRecurrence
    (Z : CriticalZeroCountSupport)
    (hAsym : FaceCoreAsymptotics)
    (hPort : QuantitativeChenFaceCoreCompatiblePort)
    (hBudgetChoice : ChenFixedBudgetChoice)
    (hLaw : CanonicalFaceCoreCofinalEntropyGap) :
    CofinalHeightPositiveFaceRecurrence := by
  intro slack₀ ε hε
  obtain ⟨Cmass, hCmass, Nm, hMass⟩ :=
    criticalZeroSupport_to_positiveFaceMassUpper Z
  obtain ⟨M₀, hM₀, hM₀err⟩ :=
    hBudgetChoice Cmass ε hCmass hε
  obtain ⟨slack, hslack, M, hM₀M, hLawCof⟩ :=
    hLaw slack₀ M₀ hM₀
  have hM : 1 ≤ M := hM₀.trans hM₀M
  have hMerr :
      faceChenFixedBudgetError M * Cmass ≤ ε / 4 := by
    have hmono := faceChenFixedBudgetError_antitone hM₀ hM₀M
    exact (mul_le_mul_of_nonneg_right hmono hCmass).trans hM₀err
  let cLoc : ℝ := Real.pi ^ 3 / 2
  have hcLoc : 0 ≤ cLoc := by dsimp [cLoc]; positivity
  let denom : ℝ := cLoc * Cmass + 1
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  obtain ⟨Ntail, hTail⟩ := hAsym.1 (ε / 4) (by linarith)
  refine ⟨slack, hslack, ?_⟩
  intro H₀
  let Hstart := max H₀ (max Nm Ntail)
  obtain ⟨H, hHs, gap, hgap, hCompat, hForms, hRatio⟩ :=
    hLawCof (ε / (4 * denom)) (by positivity) Hstart
  have hH₀ : H₀ ≤ H := (le_max_left H₀ _).trans hHs
  have hm : Nm ≤ H :=
    (le_max_left Nm Ntail).trans
      ((le_max_right H₀ _).trans hHs)
  have ht : Ntail ≤ H :=
    (le_max_right Nm Ntail).trans
      ((le_max_right H₀ _).trans hHs)
  have hActive : positiveFaceActive (max H 2) := by
    unfold positiveFaceActive
    exact le_max_right _ _
  -- If the selected H is below the harmless finite activity threshold, enlarge
  -- the starting height and reapply cofinality.
  by_cases hH2 : positiveFaceActive H
  · let start : ℝ := faceBlockY slack H - (1 / 2 : ℝ)
    let L : ℝ := faceBlockY slack H
    have hL : 0 < L := by dsimp [L, faceBlockY]; positivity
    obtain ⟨t, hstart, hend, hcore⟩ :=
      hPort H M hM gap start L hgap hL hCompat hForms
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
    have hloc' :
        cLoc * Cmass *
            ((M : ℝ) ^
              (criticalZeroCoordinateCount (faceCoreHeight H))) /
            (faceBlockY slack H * gap) ≤ ε / 4 := by
      have hcoeff : cLoc * Cmass ≤ denom := by
        dsimp [denom]
        linarith
      have hnon :
          0 ≤ ((M : ℝ) ^
              (criticalZeroCoordinateCount (faceCoreHeight H))) /
            (faceBlockY slack H * gap) := by positivity
      calc
        cLoc * Cmass *
            ((M : ℝ) ^
              (criticalZeroCoordinateCount (faceCoreHeight H))) /
            (faceBlockY slack H * gap)
          =
            (cLoc * Cmass) *
              (((M : ℝ) ^
                (criticalZeroCoordinateCount (faceCoreHeight H))) /
                (faceBlockY slack H * gap)) := by ring
        _ ≤ denom * (ε / (4 * denom)) :=
          mul_le_mul hcoeff hRatio hnon (by positivity)
        _ = ε / 4 := by
          field_simp [hdenom.ne']
          ring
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
            cLoc * (Cmass * (faceLogScale H) ^ 2) *
              ((M : ℝ) ^
                (criticalZeroCoordinateCount (faceCoreHeight H))) /
              (L * gap) := by
            dsimp [cLoc]
            gcongr
        _ ≤ (ε / 4) * (faceLogScale H) ^ 2 +
            (ε / 4) * (faceLogScale H) ^ 2 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hMerr (sq_nonneg _)
          · dsimp [L]
            calc
              cLoc * (Cmass * (faceLogScale H) ^ 2) *
                  ((M : ℝ) ^
                    (criticalZeroCoordinateCount (faceCoreHeight H))) /
                  (faceBlockY slack H * gap)
                =
                  (cLoc * Cmass *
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
    refine ⟨H, hH₀, hH2, t, ⟨hleft, hright⟩, ?_⟩
    rw [positiveDefect_eq_core_add_tail]
    linarith
  · have hsmall : H < 2 := by
      unfold positiveFaceActive at hH2
      omega
    -- Re-run the cofinal law above height two.
    let Hstart' := max Hstart 2
    obtain ⟨H', hHs', gap', hgap', hCompat', hForms', hRatio'⟩ :=
      hLawCof (ε / (4 * denom)) (by positivity) Hstart'
    have hH'2 : positiveFaceActive H' := by
      unfold positiveFaceActive
      exact (le_max_right Hstart 2).trans hHs'
    have hH₀' : H₀ ≤ H' :=
      (le_max_left H₀ (max Nm Ntail)).trans
        ((le_max_left Hstart 2).trans hHs')
    have hm' : Nm ≤ H' :=
      (le_max_left Nm Ntail).trans
        ((le_max_right H₀ _).trans
          ((le_max_left Hstart 2).trans hHs'))
    have ht' : Ntail ≤ H' :=
      (le_max_right Nm Ntail).trans
        ((le_max_right H₀ _).trans
          ((le_max_left Hstart 2).trans hHs'))
    let start' : ℝ := faceBlockY slack H' - (1 / 2 : ℝ)
    let L' : ℝ := faceBlockY slack H'
    have hL' : 0 < L' := by dsimp [L', faceBlockY]; positivity
    obtain ⟨t', hstart', hend', hcore'⟩ :=
      hPort H' M hM gap' start' L' hgap' hL' hCompat' hForms'
    have hleft' : (positiveFaceRequest slack H').left < t' := by
      change faceBlockY slack H' - 1 < t'
      dsimp [start'] at hstart'
      linarith
    have hright' : t' < (positiveFaceRequest slack H').right := by
      change t' < 2 * faceBlockY slack H' + 1
      dsimp [start', L'] at hend'
      linarith
    have hfullMass' := hMass H' hm'
    have hcoreMass' :
        faceCoreMass H' ≤ Cmass * (faceLogScale H') ^ 2 :=
      (faceCoreMass_le_fullMass H').trans hfullMass'
    have hloc'' :
        cLoc * Cmass *
            ((M : ℝ) ^
              (criticalZeroCoordinateCount (faceCoreHeight H'))) /
            (faceBlockY slack H' * gap') ≤ ε / 4 := by
      have hcoeff : cLoc * Cmass ≤ denom := by
        dsimp [denom]
        linarith
      have hnon :
          0 ≤ ((M : ℝ) ^
              (criticalZeroCoordinateCount (faceCoreHeight H'))) /
            (faceBlockY slack H' * gap') := by positivity
      calc
        cLoc * Cmass *
            ((M : ℝ) ^
              (criticalZeroCoordinateCount (faceCoreHeight H'))) /
            (faceBlockY slack H' * gap')
          =
            (cLoc * Cmass) *
              (((M : ℝ) ^
                (criticalZeroCoordinateCount (faceCoreHeight H'))) /
                (faceBlockY slack H' * gap')) := by ring
        _ ≤ denom * (ε / (4 * denom)) :=
          mul_le_mul hcoeff hRatio' hnon (by positivity)
        _ = ε / 4 := by
          field_simp [hdenom.ne']
          ring
    have hcoreDef' :
        faceCorePositiveDefect H' t' ≤
          (ε / 2) * (faceLogScale H') ^ 2 := by
      calc
        faceCorePositiveDefect H' t'
          ≤ faceChenFixedBudgetError M * faceCoreMass H' +
            (Real.pi ^ 3 / 2) * faceCoreMass H' *
              ((M : ℝ) ^
                (criticalZeroCoordinateCount (faceCoreHeight H'))) /
              (L' * gap') := hcore'
        _ ≤
          faceChenFixedBudgetError M *
              (Cmass * (faceLogScale H') ^ 2) +
            cLoc * (Cmass * (faceLogScale H') ^ 2) *
              ((M : ℝ) ^
                (criticalZeroCoordinateCount (faceCoreHeight H'))) /
              (L' * gap') := by
            dsimp [cLoc]
            gcongr
        _ ≤ (ε / 4) * (faceLogScale H') ^ 2 +
            (ε / 4) * (faceLogScale H') ^ 2 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hMerr (sq_nonneg _)
          · dsimp [L']
            calc
              cLoc * (Cmass * (faceLogScale H') ^ 2) *
                  ((M : ℝ) ^
                    (criticalZeroCoordinateCount (faceCoreHeight H'))) /
                  (faceBlockY slack H' * gap')
                =
                  (cLoc * Cmass *
                    ((M : ℝ) ^
                      (criticalZeroCoordinateCount (faceCoreHeight H'))) /
                    (faceBlockY slack H' * gap')) *
                    (faceLogScale H') ^ 2 := by ring
              _ ≤ (ε / 4) * (faceLogScale H') ^ 2 :=
                mul_le_mul_of_nonneg_right hloc'' (sq_nonneg _)
        _ = (ε / 2) * (faceLogScale H') ^ 2 := by ring
    have htailMass' :
        (positiveFaceWeightedPacket H').mass - faceCoreMass H' ≤
          (ε / 4) * (faceLogScale H') ^ 2 :=
      hTail H' ht'
    have htailDef' :
        faceTailPositiveDefect H' t' ≤
          (ε / 2) * (faceLogScale H') ^ 2 := by
      exact (faceTailPositiveDefect_le H' t').trans
        (by
          have hx := mul_le_mul_of_nonneg_left htailMass'
            (by norm_num : (0 : ℝ) ≤ 2)
          nlinarith)
    refine ⟨H', hH₀', hH'2, t', ⟨hleft', hright'⟩, ?_⟩
    rw [positiveDefect_eq_core_add_tail]
    linarith

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
