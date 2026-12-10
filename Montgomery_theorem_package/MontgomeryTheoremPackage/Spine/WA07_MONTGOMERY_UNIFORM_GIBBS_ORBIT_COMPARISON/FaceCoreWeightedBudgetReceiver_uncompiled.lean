import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreWeightedBudgetSpecialization_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreCompatibleReceiver_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
The current common-budget cofinal law supplies the receiver-compatible
coordinatewise weighted-budget law.
-/
theorem commonBudgetEntropyGap_to_weightedSlackCofinal
    (Z : CriticalZeroCountSupport)
    (hChoice : ChenFixedBudgetChoice)
    (hLaw : CanonicalFaceCoreCofinalEntropyGap) :
    CanonicalFaceCoreWeightedBudgetSlackCofinalEntropyGap := by
  intro slack₀ ε hε
  obtain ⟨Cmass, hCmass, Nm, hMass⟩ :=
    criticalZeroSupport_to_positiveFaceMassUpper Z
  obtain ⟨M₀, hM₀, hM₀err⟩ :=
    hChoice Cmass ε hCmass hε
  obtain ⟨slack, hslack, M, hM₀M, hCof⟩ :=
    hLaw slack₀ M₀ hM₀
  have hM : 1 ≤ M := hM₀.trans hM₀M
  have hErrM :
      faceChenFixedBudgetError M * Cmass ≤ ε / 4 := by
    have hmono := faceChenFixedBudgetError_antitone hM₀ hM₀M
    exact (mul_le_mul_of_nonneg_right hmono hCmass).trans hM₀err
  let denom : ℝ := Cmass + 1
  have hdenom : 0 < denom := by
    dsimp [denom]
    linarith
  refine ⟨slack, hslack, ?_⟩
  intro H₀
  let Hstart := max H₀ (max Nm 2)
  obtain ⟨H, hHs, gap, hgap, hCompat, hForms, hRatio⟩ :=
    hCof (ε / (4 * denom)) (by positivity) Hstart
  have hH₀ : H₀ ≤ H :=
    (le_max_left H₀ _).trans hHs
  have hm : Nm ≤ H :=
    (le_max_left Nm 2).trans
      ((le_max_right H₀ _).trans hHs)
  have hActive : positiveFaceActive H := by
    unfold positiveFaceActive
    exact (le_max_right Nm 2).trans
      ((le_max_right H₀ _).trans hHs)
  let B : FaceCoreBudget H := constantFaceCoreBudget H M
  refine ⟨H, hH₀, hActive, B,
    constantFaceCoreBudget_admissible hM, gap, hgap, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact hCompat k ((weightedMode_constant_iff k).mp hk)
  · intro k hk hnonzero
    exact hForms k ((weightedMode_constant_iff k).mp hk) hnonzero
  · rw [weightedApproximationCost_constant H M]
    have hmass := hMass H hm
    calc
      faceChenFixedBudgetError M * faceCoreMass H
        ≤ faceChenFixedBudgetError M *
            (Cmass * (faceLogScale H) ^ 2) := by
              gcongr
              exact (faceCoreMass_le_fullMass H).trans hmass
      _ =
        (faceChenFixedBudgetError M * Cmass) *
          (faceLogScale H) ^ 2 := by ring
      _ ≤ (ε / 4) * (faceLogScale H) ^ 2 :=
        mul_le_mul_of_nonneg_right hErrM (sq_nonneg _)
      _ ≤ ε * (faceLogScale H) ^ 2 := by
        gcongr
        linarith
  · rw [weightedEntropyFactor_constant H M]
    have hmass := hMass H hm
    have hcoreMass :
        faceCoreMass H ≤ Cmass * (faceLogScale H) ^ 2 :=
      (faceCoreMass_le_fullMass H).trans hmass
    have hratioNonneg :
        0 ≤
          ((M : ℝ) ^
            (criticalZeroCoordinateCount (faceCoreHeight H))) /
          (faceBlockY slack H * gap) := by
      positivity
    calc
      faceCoreMass H *
          ((M : ℝ) ^
            (criticalZeroCoordinateCount (faceCoreHeight H))) /
          (faceBlockY slack H * gap)
        =
          faceCoreMass H *
            (((M : ℝ) ^
              (criticalZeroCoordinateCount (faceCoreHeight H))) /
              (faceBlockY slack H * gap)) := by ring
      _ ≤
          (Cmass * (faceLogScale H) ^ 2) *
            (((M : ℝ) ^
              (criticalZeroCoordinateCount (faceCoreHeight H))) /
              (faceBlockY slack H * gap)) :=
        mul_le_mul_of_nonneg_right hcoreMass hratioNonneg
      _ ≤
          (Cmass * (faceLogScale H) ^ 2) *
            (ε / (4 * denom)) := by
        exact mul_le_mul_of_nonneg_left hRatio (by positivity)
      _ ≤ ε * (faceLogScale H) ^ 2 := by
        have hfrac : Cmass / denom ≤ 1 := by
          dsimp [denom]
          exact (div_le_one hdenom).2 (by linarith)
        have hnon : 0 ≤ (faceLogScale H) ^ 2 := sq_nonneg _
        calc
          (Cmass * (faceLogScale H) ^ 2) *
              (ε / (4 * denom))
            =
              (Cmass / denom) *
                (ε / 4 * (faceLogScale H) ^ 2) := by
                  field_simp [hdenom.ne']
                  ring
          _ ≤ 1 * (ε / 4 * (faceLogScale H) ^ 2) :=
            mul_le_mul_of_nonneg_right hfrac (by positivity)
          _ ≤ ε * (faceLogScale H) ^ 2 := by
            nlinarith

/--
Coordinatewise weighted Chen plus the weighted cofinal entropy-gap law gives
the weak face recurrence actually consumed by Montgomery.
-/
theorem weightedSlackCofinalEntropyGap_to_recurrence
    (hAsym : FaceCoreAsymptotics)
    (hPort : QuantitativeChenFaceCoreWeightedBudgetPort)
    (hLaw : CanonicalFaceCoreWeightedBudgetSlackCofinalEntropyGap) :
    CofinalHeightPositiveFaceRecurrence := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hPort⟩ := hPort
  intro slack₀ ε hε
  let C : ℝ := C₁ + C₂ + 1
  have hC : 0 < C := by
    dsimp [C]
    linarith
  let δ : ℝ := ε / (8 * C)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  obtain ⟨slack, hslack, hLawH⟩ := hLaw slack₀ δ hδ
  obtain ⟨Ntail, hTail⟩ := hAsym.1 (ε / 4) (by linarith)
  refine ⟨slack, hslack, ?_⟩
  intro H₀
  obtain ⟨H, hH₀, hActive, B, hBadm, gap, hgap,
    hCompat, hForms, hApprox, hLoc⟩ :=
    hLawH (max H₀ Ntail)
  have hH₀' : H₀ ≤ H := (le_max_left H₀ Ntail).trans hH₀
  have ht : Ntail ≤ H := (le_max_right H₀ Ntail).trans hH₀
  let start : ℝ := faceBlockY slack H - (1 / 2 : ℝ)
  let L : ℝ := faceBlockY slack H
  have hL : 0 < L := by
    dsimp [L, faceBlockY]
    positivity
  obtain ⟨t, hstart, hend, hcore⟩ :=
    hPort H B hBadm gap start L hgap hL hCompat hForms
  have hleft : (positiveFaceRequest slack H).left < t := by
    change faceBlockY slack H - 1 < t
    dsimp [start] at hstart
    linarith
  have hright : t < (positiveFaceRequest slack H).right := by
    change t < 2 * faceBlockY slack H + 1
    dsimp [start, L] at hend
    linarith
  have hcoreBound :
      faceCorePositiveDefect H t ≤
        (ε / 2) * (faceLogScale H) ^ 2 := by
    have hA :
        C₁ * faceWeightedBudgetApproximationCost B ≤
          C₁ * (δ * (faceLogScale H) ^ 2) :=
      mul_le_mul_of_nonneg_left hApprox hC₁.le
    have hB :
        C₂ * faceCoreMass H *
            faceWeightedBudgetEntropyFactor B / (L * gap)
          ≤
        C₂ * (δ * (faceLogScale H) ^ 2) := by
      dsimp [L]
      exact mul_le_mul_of_nonneg_left hLoc hC₂.le
    have hsum :
        C₁ * faceWeightedBudgetApproximationCost B +
            C₂ * faceCoreMass H *
              faceWeightedBudgetEntropyFactor B / (L * gap)
          ≤
        (C₁ + C₂) * δ * (faceLogScale H) ^ 2 := by
      calc
        _ ≤
          C₁ * (δ * (faceLogScale H) ^ 2) +
            C₂ * (δ * (faceLogScale H) ^ 2) :=
              add_le_add hA hB
        _ = _ := by ring
    have hcoeff : (C₁ + C₂) * δ ≤ ε / 8 := by
      dsimp [δ, C]
      have hsumC : C₁ + C₂ ≤ C := by
        dsimp [C]
        linarith
      have hnon : 0 ≤ C₁ + C₂ := by linarith
      have hfrac : (C₁ + C₂) / C ≤ 1 := by
        exact (div_le_one hC).2 hsumC
      calc
        (C₁ + C₂) * (ε / (8 * C))
          = ((C₁ + C₂) / C) * (ε / 8) := by
              field_simp [hC.ne']
              ring
        _ ≤ 1 * (ε / 8) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = ε / 8 := by ring
    exact hcore.trans (hsum.trans (by
      have hs : 0 ≤ (faceLogScale H) ^ 2 := sq_nonneg _
      have := mul_le_mul_of_nonneg_right hcoeff hs
      nlinarith))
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
  refine ⟨H, hH₀', hActive, t, ⟨hleft, hright⟩, ?_⟩
  rw [positiveDefect_eq_core_add_tail]
  linarith

/-- Compatibility proposition is inhabited by the theoremic receiver. -/
theorem weightedEntropyGapToCofinalHeightRecurrence :
    WeightedEntropyGapToCofinalHeightRecurrence := by
  intro _Z hAsym hPort hLaw
  exact weightedSlackCofinalEntropyGap_to_recurrence hAsym hPort hLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
