import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreWeightedBudgetEntropyGap_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceMassUpper_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ChenBudgetChoice_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Reindexing the selected core by actual distinct zeros preserves its mass. -/
theorem faceCoreWeightAtZero_sum_eq (H : ℕ) :
    (∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
      faceCoreWeightAtZero H s) =
      faceCoreMass H := by
  let e := (faceCoreIndexEquivZero H).symm
  calc
    (∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        faceCoreWeightAtZero H s)
      =
      ∑ i : FaceCoreIndexType H,
        (positiveFaceWeightedPacket H).weight i.1 := by
          exact Fintype.sum_equiv e _ _ (fun s => by
            unfold faceCoreWeightAtZero
            simp [e])
    _ = faceCoreMass H := by
      unfold faceCoreMass FaceCoreIndexType
      simp only [Finset.sum_ite_irrel]
      rw [← Finset.sum_subtype_eq_sum_filter]
      rfl

/-- Constant coordinatewise budget on the selected core. -/
def constantFaceCoreBudget (H M : ℕ) : FaceCoreBudget H :=
  fun _ => M

theorem constantFaceCoreBudget_admissible
    {H M : ℕ} (hM : 1 ≤ M) :
    (constantFaceCoreBudget H M).Admissible := by
  intro s
  exact hM

/-- Common budget reproduces the old Chen approximation cost exactly. -/
theorem weightedApproximationCost_constant
    (H M : ℕ) :
    faceWeightedBudgetApproximationCost
        (constantFaceCoreBudget H M)
      =
    faceChenFixedBudgetError M * faceCoreMass H := by
  unfold faceWeightedBudgetApproximationCost constantFaceCoreBudget
  rw [← Finset.mul_sum]
  rw [faceCoreWeightAtZero_sum_eq]

/-- Common budget reproduces the old M^N localization entropy factor exactly. -/
theorem weightedEntropyFactor_constant
    (H M : ℕ) :
    faceWeightedBudgetEntropyFactor
        (constantFaceCoreBudget H M)
      =
    (M : ℝ) ^
      (criticalZeroCoordinateCount (faceCoreHeight H)) := by
  unfold faceWeightedBudgetEntropyFactor constantFaceCoreBudget
  rw [Finset.prod_const]
  simp [criticalZeroCoordinateCount]

/-- Constant-budget mode predicates coincide. -/
theorem weightedMode_constant_iff
    {H M : ℕ}
    (k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ) :
    FaceCoreModeWithinWeightedBudget
        (constantFaceCoreBudget H M) k
      ↔
    FaceCoreModeWithinFixedBudget M k := by
  rfl

/--
The current common-budget cofinal entropy-gap law therefore supplies the
receiver-compatible weighted adaptive law on the fixed thin core.
-/
theorem commonBudgetEntropyGap_to_weighted
    (Z : CriticalZeroCountSupport)
    (hAsym : FaceCoreAsymptotics)
    (hChoice : ChenFixedBudgetChoice)
    (hLaw : CanonicalFaceCoreCofinalEntropyGap) :
    CanonicalFaceCoreWeightedBudgetCofinalEntropyGap := by
  intro slack₀ ε hε H₀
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
  obtain ⟨Ntail, hTail⟩ := hAsym.1 (ε / 12) (by linarith)
  let Hstart := max H₀ (max Nm (max Ntail 2))
  obtain ⟨H, hHstart, gap, hgap, hCompat, hForms, hRatio⟩ :=
    hCof (ε / (12 * (Cmass + 1))) (by positivity) Hstart
  have hH₀ : H₀ ≤ H :=
    (le_max_left H₀ _).trans hHstart
  have hm : Nm ≤ H :=
    (le_max_left Nm (max Ntail 2)).trans
      ((le_max_right H₀ _).trans hHstart)
  have ht : Ntail ≤ H :=
    (le_max_left Ntail 2).trans
      ((le_max_right Nm _).trans
        ((le_max_right H₀ _).trans hHstart))
  have hH2 : positiveFaceActive H := by
    unfold positiveFaceActive
    exact (le_max_right Ntail 2).trans
      ((le_max_right Nm _).trans
        ((le_max_right H₀ _).trans hHstart))
  let B : FaceCoreBudget H := constantFaceCoreBudget H M
  refine ⟨slack, hslack, H, hH₀, hH2, B,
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
              exact faceCoreMass_le_fullMass H |>.trans hmass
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
            (ε / (12 * (Cmass + 1))) := by
        exact mul_le_mul_of_nonneg_left hRatio (by positivity)
      _ ≤ ε * (faceLogScale H) ^ 2 := by
        have hC1 : 0 < Cmass + 1 := by linarith
        have hfrac : Cmass / (Cmass + 1) ≤ 1 :=
          (div_le_one hC1).2 (by linarith)
        field_simp [hC1.ne']
        nlinarith [sq_nonneg (faceLogScale H)]

/-- Compatibility proposition is inhabited by the theoremic specialization. -/
theorem commonBudgetEntropyGapToWeighted :
    CommonBudgetEntropyGapToWeighted := by
  intro Z hAsym hChoice hLaw
  exact commonBudgetEntropyGap_to_weighted Z hAsym hChoice hLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
