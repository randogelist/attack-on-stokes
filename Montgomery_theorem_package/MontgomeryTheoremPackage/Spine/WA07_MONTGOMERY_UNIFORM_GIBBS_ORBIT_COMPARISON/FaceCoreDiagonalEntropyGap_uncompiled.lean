import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenDiagonalCofinal_uncompiled

set_option autoImplicit false
noncomputable section

open Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Exact entropy-gap face law.

For every lower slack threshold and lower finite Fourier budget, one may move
jointly to a larger slack and budget and choose an eventual positive gap
function Δ(H).  Exact bounded relations are allowed when they are compatible
with the quarter-phase target.  Every nonzero bounded form is at least Δ(H),
and the only quantitative requirement is the localization ratio

    M^N(U) / (Y * Δ(H)) -> 0.

This is strictly weaker than prescribing any particular exponential lower
bound for Δ(H).
-/
def CanonicalFaceCoreDiagonalEntropyGap : Prop :=
  ∀ slack₀ M₀ : ℕ,
    1 ≤ M₀ →
      ∃ slack : ℕ, slack₀ ≤ slack ∧
        ∃ M : ℕ, M₀ ≤ M ∧
          ∃ gap : ℕ → ℝ,
            (∃ N₀ : ℕ, ∀ H : ℕ, N₀ ≤ H →
              0 < gap H ∧
              (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
                FaceCoreModeWithinFixedBudget M k →
                FaceCoreQuarterCompatible k) ∧
              (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
                FaceCoreModeWithinFixedBudget M k →
                faceCoreLinearForm H k ≠ 0 →
                gap H ≤ |faceCoreLinearForm H k|)) ∧
            (∀ ε : ℝ, 0 < ε →
              ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
                ((M : ℝ) ^
                    (criticalZeroCoordinateCount (faceCoreHeight H))) /
                    (faceBlockY slack H * gap H) ≤ ε)

/--
Chen receiver from the exact entropy-gap law.

No prescribed exponential small-divisor scale and no separate localization
asymptotic are required: the research law contains exactly the ratio consumed
by the quantitative Chen theorem.
-/
theorem chenEntropyGap_to_positiveFaceCofinalRecurrence
    (Z : CriticalZeroCountSupport)
    (hAsym : FaceCoreAsymptotics)
    (hPort : QuantitativeChenFaceCoreCompatiblePort)
    (hBudgetChoice : ChenFixedBudgetChoice)
    (hLaw : CanonicalFaceCoreDiagonalEntropyGap) :
    CofinalSlackPositiveFaceRecurrence := by
  intro slack₀ ε hε
  obtain ⟨Cmass, hCmass, Nm, hMass⟩ :=
    criticalZeroSupport_to_positiveFaceMassUpper Z
  obtain ⟨M₀, hM₀, hM₀err⟩ :=
    hBudgetChoice Cmass ε hCmass hε
  obtain ⟨slack, hslack, M, hM₀M, gap, hGapData, hRatio⟩ :=
    hLaw slack₀ M₀ hM₀
  obtain ⟨Ng, hGapH⟩ := hGapData
  have hM : 1 ≤ M := hM₀.trans hM₀M
  have hMerr :
      faceChenFixedBudgetError M * Cmass ≤ ε / 4 := by
    have hmono := faceChenFixedBudgetError_antitone hM₀ hM₀M
    exact (mul_le_mul_of_nonneg_right hmono hCmass).trans hM₀err
  let cLoc : ℝ := Real.pi ^ 3 / 2
  have hcLoc : 0 ≤ cLoc := by
    dsimp [cLoc]
    positivity
  let denom : ℝ := cLoc * Cmass + 1
  have hdenom : 0 < denom := by
    dsimp [denom]
    positivity
  obtain ⟨Nloc, hLoc⟩ :=
    hRatio (ε / (4 * denom)) (by positivity)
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
  obtain ⟨hgapPos, hCompat, hGap⟩ := hGapH H hg
  let start : ℝ := faceBlockY slack H - (1 / 2 : ℝ)
  let L : ℝ := faceBlockY slack H
  have hL : 0 < L := by
    dsimp [L, faceBlockY]
    positivity
  obtain ⟨t, hstart, hend, hcore⟩ :=
    hPort H M hM (gap H) start L hgapPos hL hCompat (by
      intro k hk hnonzero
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
  have hratio := hLoc H hl
  have hloc' :
      cLoc * Cmass *
          ((M : ℝ) ^
            (criticalZeroCoordinateCount (faceCoreHeight H))) /
          (faceBlockY slack H * gap H) ≤ ε / 4 := by
    have hbase :
        ((M : ℝ) ^
            (criticalZeroCoordinateCount (faceCoreHeight H))) /
          (faceBlockY slack H * gap H)
          ≤ ε / (4 * denom) := hratio
    have hcoeff : cLoc * Cmass ≤ denom := by
      dsimp [denom]
      linarith
    have hnon :
        0 ≤ ((M : ℝ) ^
            (criticalZeroCoordinateCount (faceCoreHeight H))) /
          (faceBlockY slack H * gap H) := by
      positivity
    calc
      cLoc * Cmass *
          ((M : ℝ) ^
            (criticalZeroCoordinateCount (faceCoreHeight H))) /
          (faceBlockY slack H * gap H)
        =
          (cLoc * Cmass) *
            (((M : ℝ) ^
              (criticalZeroCoordinateCount (faceCoreHeight H))) /
              (faceBlockY slack H * gap H)) := by ring
      _ ≤ denom * (ε / (4 * denom)) := by
        exact mul_le_mul hcoeff hbase hnon (by positivity)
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
            (L * gap H) := hcore
      _ ≤
        faceChenFixedBudgetError M *
            (Cmass * (faceLogScale H) ^ 2) +
          cLoc * (Cmass * (faceLogScale H) ^ 2) *
            ((M : ℝ) ^
              (criticalZeroCoordinateCount (faceCoreHeight H))) /
            (L * gap H) := by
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
                (faceBlockY slack H * gap H)
              =
                (cLoc * Cmass *
                  ((M : ℝ) ^
                    (criticalZeroCoordinateCount (faceCoreHeight H))) /
                  (faceBlockY slack H * gap H)) *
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
The stronger exponential diagonal law supplies the exact entropy-gap law once
the classical localization asymptotic is available.
-/
theorem diagonalSmallDivisor_to_entropyGap
    (Z : CriticalZeroCountSupport)
    (hFits : ChenLocalizationFitsFaceBlock)
    (hDiag : CanonicalFaceCoreDiagonalCofinalSmallDivisor) :
    CanonicalFaceCoreDiagonalEntropyGap := by
  intro slack₀ M₀ hM₀
  obtain ⟨slack, hslack, M, hM, C, hC, N₀, hDiagH⟩ :=
    hDiag slack₀ M₀ hM₀
  let gap : ℕ → ℝ := fun H =>
    C * Real.exp
      (-(Real.rpow (faceHeight H)
        (1 + faceELIEpsilon slack)))
  refine ⟨slack, hslack, M, hM, gap, ?_, ?_⟩
  · refine ⟨N₀, ?_⟩
    intro H hH
    obtain ⟨hCompat, hGap⟩ := hDiagH H hH
    refine ⟨?_, hCompat, ?_⟩
    · dsimp [gap]
      positivity
    · intro k hk hnonzero
      dsimp [gap]
      exact hGap k hk hnonzero
  · intro ε hε
    let cLoc : ℝ := Real.pi ^ 3 / 2
    have hcLoc : 0 < cLoc := by
      dsimp [cLoc]
      positivity
    have hMone : 1 ≤ M := hM₀.trans hM
    obtain ⟨N, hN⟩ :=
      hFits Z 1 (by norm_num) slack M hMone C hC
        (4 * cLoc * ε) (by positivity)
    refine ⟨N, ?_⟩
    intro H hH
    have hh := hN H hH
    dsimp [cLoc, gap] at hh ⊢
    have hc : 0 < Real.pi ^ 3 / 2 := by positivity
    have hnon :
        0 ≤
          ((M : ℝ) ^
            (criticalZeroCoordinateCount (faceCoreHeight H))) /
          (faceBlockY slack H *
            (C * Real.exp
              (-(Real.rpow (faceHeight H)
                (1 + faceELIEpsilon slack))))) := by
      positivity
    have hscaled :
        (Real.pi ^ 3 / 2) *
          (((M : ℝ) ^
            (criticalZeroCoordinateCount (faceCoreHeight H))) /
          (faceBlockY slack H *
            (C * Real.exp
              (-(Real.rpow (faceHeight H)
                (1 + faceELIEpsilon slack)))))) ≤
          (Real.pi ^ 3 / 2) * ε := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hh
    exact (mul_le_mul_left hc).mp hscaled


end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
