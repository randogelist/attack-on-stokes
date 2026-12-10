import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreKroneckerLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceKroneckerElementary_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceMassUpper_uncompiled

set_option autoImplicit false
noncomputable section

open Filter Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- The thin core mass is bounded by the full positive-face mass. -/
theorem faceCoreMass_le_fullMass (H : ℕ) :
    faceCoreMass H ≤ (positiveFaceWeightedPacket H).mass := by
  unfold faceCoreMass WeightedPhasePacket.mass
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : faceCoreIndex H i
  · simp [hi]
  · simp [hi, (positiveFaceWeightedPacket H).weight_nonneg i]

/--
Stronger form of the elementary critical-time comparison: the entire
quantitative-Kronecker search interval is eventually shorter than one face
block scale Y itself.
-/
theorem kroneckerGapFitsFaceBlock_strong
    (slack : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      8 * Real.pi /
          (C * Real.exp
            (-(Real.rpow (faceHeight H)
              (1 + faceELIEpsilon slack))))
        < faceBlockY slack H := by
  let a : ℝ := faceTimeExponent slack
  let b : ℝ := 1 + faceELIEpsilon slack
  let d : ℝ := a - b
  have hb : 0 < b := by
    dsimp [b]
    linarith [faceELIEpsilon_pos slack]
  have hd : 0 < d := by
    dsimp [d, a, b]
    linarith [faceSmallDivisorExponent_lt_timeExponent slack]
  let K : ℝ := 8 * Real.pi / C
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hTd :
      Tendsto (fun H : ℕ => Real.rpow (faceHeight H) d) atTop atTop :=
    (Real.tendsto_rpow_atTop hd).comp faceHeight_tendsto_atTop
  have hTb :
      Tendsto (fun H : ℕ => Real.rpow (faceHeight H) b) atTop atTop :=
    (Real.tendsto_rpow_atTop hb).comp faceHeight_tendsto_atTop
  have evd :
      ∀ᶠ H : ℕ in atTop, 2 < Real.rpow (faceHeight H) d :=
    hTd.eventually (eventually_gt_atTop 2)
  have evb :
      ∀ᶠ H : ℕ in atTop,
        Real.log K + 1 < Real.rpow (faceHeight H) b :=
    hTb.eventually (eventually_gt_atTop (Real.log K + 1))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (evd.and evb)
  refine ⟨N, ?_⟩
  intro H hH
  obtain ⟨hTd2, hTbK⟩ := hN H hH
  let T := faceHeight H
  have hT : 0 < T := faceHeight_pos H
  have hpowadd :
      Real.rpow T a = Real.rpow T b * Real.rpow T d := by
    have had : b + d = a := by
      dsimp [d]
      ring
    rw [← had, Real.rpow_add hT.le]
  have hdiff :
      Real.log K + Real.rpow T b < Real.rpow T a := by
    rw [hpowadd]
    have hTbpos : 0 < Real.rpow T b := Real.rpow_pos_of_pos hT _
    have hfactor : 1 < Real.rpow T d - 1 := by linarith
    have hprod :
        Real.rpow T b < Real.rpow T b * (Real.rpow T d - 1) :=
      (lt_mul_iff_one_lt_right hTbpos).2 hfactor
    have hlog : Real.log K < Real.rpow T b := by linarith
    nlinarith
  have hexp :
      K * Real.exp (Real.rpow T b) < Real.exp (Real.rpow T a) := by
    rw [← Real.exp_log hK, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr hdiff
  have hleft :
      8 * Real.pi / (C * Real.exp (-(Real.rpow T b))) =
        K * Real.exp (Real.rpow T b) := by
    dsimp [K]
    rw [Real.exp_neg]
    field_simp [hC.ne', Real.exp_ne_zero]
    ring
  rw [hleft]
  change K * Real.exp (Real.rpow T b) <
    Real.exp (Real.rpow T a)
  exact hexp

/--
All theoremic face layers assembled: once the literal quantitative Kronecker
port and the thin-core small-divisor law are supplied, the actual positive
face recurrence witness follows.
-/
theorem coreKroneckerLI_to_positiveFaceRecurrence
    (Z : CriticalZeroCountSupport)
    (hAsym : FaceCoreAsymptotics)
    (hPort : QuantitativeKroneckerFaceCorePort)
    (hLI : CanonicalFaceCoreKroneckerLogarithmicLI) :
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
  obtain ⟨Cgap, hCgap, Ng, hGap⟩ := hLI slack η hη hηhalf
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
  let gap : ℝ :=
    Cgap * Real.exp
      (-(Real.rpow (faceHeight H)
        (1 + faceELIEpsilon slack)))
  have hgapPos : 0 < gap := by
    dsimp [gap]
    positivity
  have hgapBound :
      ∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
        (∀ s, Int.natAbs (k s) ≤ faceCoreKroneckerCoefficientBudget η H) →
        (∃ s, k s ≠ 0) →
        gap ≤
          |∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
              (k s : ℝ) * s.1.im| := by
    exact hGap H hg
  let start := faceBlockY slack H - (1 / 2 : ℝ)
  obtain ⟨t, hstart, hend, hbox⟩ :=
    hPort H η gap start hη hηhalf hgapPos hgapBound
  have hcost : 8 * Real.pi / gap < faceBlockY slack H := by
    dsimp [gap]
    exact hFit H hf
  have hleft :
      (positiveFaceRequest slack H).left < t := by
    change faceBlockY slack H - 1 < t
    dsimp [start] at hstart
    linarith
  have hright :
      t < (positiveFaceRequest slack H).right := by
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
        have := mul_le_mul_of_nonneg_left htailMass (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith)
  refine ⟨t, ?_, ?_⟩
  · exact ⟨hleft, hright⟩
  · rw [positiveDefect_eq_core_add_tail]
    linarith

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
