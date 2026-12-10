import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenCofinalLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ChenErrorAntitone_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CriticalScale_uncompiled

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Eventually every sufficiently large slack has critical-time exponent below
1+eta.
-/
theorem eventually_faceTimeExponent_lt_one_add
    {η : ℝ} (hη : 0 < η) :
    ∃ R : ℕ, ∀ slack : ℕ, R ≤ slack →
      faceTimeExponent slack < 1 + η := by
  have hev :
      ∀ᶠ slack : ℕ in atTop,
        faceTimeExponent slack < 1 + η :=
    faceTimeExponent_tendsto_one.eventually
      (lt_mem_nhds (by linarith : (1 : ℝ) < 1 + η))
  exact eventually_atTop.1 hev

/--
Joint cofinal face small-divisor law.

For every requested lower slack threshold r₀ and coefficient threshold M₀,
one may move simultaneously to some larger slack r and larger finite budget M
for which the target-compatible bounded small-divisor law holds eventually.

This is strictly weaker than requiring cofinal coefficient budgets separately
for every fixed slack.
-/
def CanonicalFaceCoreDiagonalCofinalSmallDivisor : Prop :=
  ∀ slack₀ M₀ : ℕ,
    1 ≤ M₀ →
      ∃ slack : ℕ, slack₀ ≤ slack ∧
        ∃ M : ℕ, M₀ ≤ M ∧
          ∃ C : ℝ, 0 < C ∧
            ∃ N₀ : ℕ, ∀ H : ℕ, N₀ ≤ H →
              (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
                FaceCoreModeWithinFixedBudget M k →
                FaceCoreQuarterCompatible k) ∧
              (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
                FaceCoreModeWithinFixedBudget M k →
                faceCoreLinearForm H k ≠ 0 →
                C * Real.exp
                    (-(Real.rpow (faceHeight H)
                        (1 + faceELIEpsilon slack))) ≤
                  |faceCoreLinearForm H k|)

/--
The stronger cofinal-M-for-every-slack law implies the diagonal cofinal law.
-/
theorem cofinalBoundedCompatible_implies_diagonal
    (h : CanonicalFaceCoreCofinalBoundedCompatibleSmallDivisor) :
    CanonicalFaceCoreDiagonalCofinalSmallDivisor := by
  intro slack₀ M₀ hM₀
  obtain ⟨M, hM, C, hC, N₀, hN⟩ := h slack₀ M₀ hM₀
  exact ⟨slack₀, le_rfl, M, hM, C, hC, N₀, hN⟩

/--
Cofinal-slack recurrence interface.

For every lower slack threshold and every requested normalized defect, some
larger slack supplies the recurrence cofinally in face height.
-/
def CofinalSlackPositiveFaceRecurrence : Prop :=
  ∀ slack₀ : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∃ slack : ℕ, slack₀ ≤ slack ∧
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t ∈ uIoo
              (positiveFaceRequest slack H).left
              (positiveFaceRequest slack H).right,
            (positiveFaceWeightedPacket H).positiveDefect t ≤
              ε * (faceLogScale H) ^ 2

/--
Direct Chen receiver from the diagonal cofinal arithmetic law to the
cofinal-slack phase recurrence.
-/
theorem chenDiagonalCofinal_to_positiveFaceCofinalRecurrence
    (Z : CriticalZeroCountSupport)
    (hAsym : FaceCoreAsymptotics)
    (hPort : QuantitativeChenFaceCoreCompatiblePort)
    (hBudgetChoice : ChenFixedBudgetChoice)
    (hFits : ChenLocalizationFitsFaceBlock)
    (hLaw : CanonicalFaceCoreDiagonalCofinalSmallDivisor) :
    CofinalSlackPositiveFaceRecurrence := by
  intro slack₀ ε hε
  obtain ⟨Cmass, hCmass, Nm, hMass⟩ :=
    criticalZeroSupport_to_positiveFaceMassUpper Z
  obtain ⟨M₀, hM₀, hM₀err⟩ :=
    hBudgetChoice Cmass ε hCmass hε
  obtain ⟨slack, hslack, M, hM₀M, Cgap, hCgap, Ng, hLawH⟩ :=
    hLaw slack₀ M₀ hM₀
  have hM : 1 ≤ M := hM₀.trans hM₀M
  have hMerr :
      faceChenFixedBudgetError M * Cmass ≤ ε / 4 := by
    have hmono :=
      faceChenFixedBudgetError_antitone hM₀ hM₀M
    exact (mul_le_mul_of_nonneg_right hmono hCmass).trans hM₀err
  obtain ⟨Nloc, hLoc⟩ :=
    hFits Z Cmass hCmass slack M hM Cgap hCgap ε hε
  obtain ⟨Ntail, hTail⟩ := hAsym.1 (ε / 4) (by linarith)
  refine ⟨slack, hslack, max Nm (max Ng (max Nloc Ntail)), ?_⟩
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
  have hloc' :
      (Real.pi ^ 3 / 2) * Cmass *
          ((M : ℝ) ^
            (criticalZeroCoordinateCount (faceCoreHeight H))) /
          (faceBlockY slack H * gap) ≤ ε / 4 := by
    dsimp [gap]
    exact hLoc H hl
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
        apply add_le_add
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

/--
The current WA05 interface (all slacks) is stronger than the cofinal-slack
recurrence and implies it trivially.
-/
theorem WA05_implies_cofinalSlackRecurrence
    (hWA05 : WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds) :
    CofinalSlackPositiveFaceRecurrence := by
  intro slack₀ ε hε
  obtain ⟨N, hN⟩ := hWA05 slack₀ ε hε
  exact ⟨slack₀, le_rfl, N, hN⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
