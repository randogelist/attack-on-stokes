import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeLowerReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ClassicalZeroCountPort_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreScale_uncompiled

set_option autoImplicit false
noncomputable section

open Filter

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Quadratic loss of the cubic B-spline multiplier from one on [0,1]. -/
theorem one_sub_upperBandlimitedMultiplier_le_six_sq
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1 - upperBandlimitedMultiplier v ≤ 6 * v ^ 2 := by
  unfold upperBandlimitedMultiplier cubicBSplineProfile
  have habs : |2 * v| = 2 * v := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hv0)]
  rw [habs]
  by_cases hhalf : v ≤ 1 / 2
  · have h1 : 2 * v ≤ 1 := by linarith
    rw [if_pos h1]
    nlinarith [mul_nonneg (sq_nonneg v) hv0]
  · have hnot1 : ¬ 2 * v ≤ 1 := by linarith
    rw [if_neg hnot1]
    have h2 : 2 * v ≤ 2 := by linarith
    rw [if_pos h2]
    have hmnon :
        0 ≤ (1 / 4 : ℝ) * (2 - 2 * v) ^ 3 := by
      exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)
    have hvsq : (1 / 4 : ℝ) ≤ v ^ 2 := by
      nlinarith [sq_nonneg (v - 1 / 2)]
    nlinarith

/-- The spline multiplier remains between zero and one on the face range. -/
theorem upperBandlimitedMultiplier_mem_unit
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ upperBandlimitedMultiplier v ∧
      upperBandlimitedMultiplier v ≤ 1 :=
  ⟨upperBandlimitedMultiplier_nonneg v,
    upperBandlimitedMultiplier_le_one v⟩

/--
Loss of the spline face mass from the full reciprocal-zero mass.
The estimate only uses the multiplicity count and the quadratic multiplier
loss.
-/
theorem splineFaceMass_loss_le
    (H : ℕ) :
    0 ≤
        criticalReciprocalMass (faceHeight H) -
          (splineFaceWeightedPacket H).mass ∧
      criticalReciprocalMass (faceHeight H) -
          (splineFaceWeightedPacket H).mass
        ≤
      12 * (criticalZeroCount (faceHeight H) : ℝ) /
        faceHeight H := by
  let T := faceHeight H
  let e := splineFaceIndexEquivZero H
  have hT : 0 < T := faceHeight_pos H
  unfold criticalReciprocalMass criticalZeroCount
  unfold WeightedPhasePacket.mass
  rw [Fintype.sum_equiv e
    (fun i : Fin (splineFaceWeightedPacket H).n =>
      (splineFaceWeightedPacket H).weight i)
    (fun s : ZetaCriticalZeroUpToHeight T =>
      (analyticOrderNatAt riemannZeta s.1 : ℝ) *
        (2 * upperBandlimitedMultiplier (s.1.im / T) / s.1.im))
    (fun i => by
      simp [T, e, splineFace_weight_eq_zero_formula])]
  constructor
  · have hterm :
      ∀ s : ZetaCriticalZeroUpToHeight T,
        0 ≤
          2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im -
          (analyticOrderNatAt riemannZeta s.1 : ℝ) *
            (2 * upperBandlimitedMultiplier (s.1.im / T) / s.1.im) := by
      intro s
      have hγ : 0 < s.1.im := s.property.2.2.1
      have hγT : s.1.im ≤ T := s.property.2.2.2
      have hv0 : 0 ≤ s.1.im / T := div_nonneg hγ.le hT.le
      have hv1 : s.1.im / T ≤ 1 := (div_le_one hT).2 hγT
      have hm := (upperBandlimitedMultiplier_mem_unit hv0 hv1).2
      have hmult :
          0 ≤ (analyticOrderNatAt riemannZeta s.1 : ℝ) := by positivity
      have hcoef :
          2 * upperBandlimitedMultiplier (s.1.im / T) / s.1.im ≤
            2 / s.1.im := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm (by norm_num)) hγ.le
      nlinarith [mul_le_mul_of_nonneg_left hcoef hmult]
    push_cast
    rw [mul_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun s _ => hterm s
  · have hterm :
      ∀ s : ZetaCriticalZeroUpToHeight T,
        2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im -
          (analyticOrderNatAt riemannZeta s.1 : ℝ) *
            (2 * upperBandlimitedMultiplier (s.1.im / T) / s.1.im)
        ≤
        12 * (analyticOrderNatAt riemannZeta s.1 : ℝ) *
          s.1.im / T ^ 2 := by
      intro s
      let γ := s.1.im
      let m : ℝ := analyticOrderNatAt riemannZeta s.1
      have hγ : 0 < γ := s.property.2.2.1
      have hγT : γ ≤ T := s.property.2.2.2
      have hv0 : 0 ≤ γ / T := div_nonneg hγ.le hT.le
      have hv1 : γ / T ≤ 1 := (div_le_one hT).2 hγT
      have hloss :=
        one_sub_upperBandlimitedMultiplier_le_six_sq hv0 hv1
      have hm : 0 ≤ m := by
        dsimp [m]
        positivity
      have hcalc :
          2 * m / γ -
              m * (2 * upperBandlimitedMultiplier (γ / T) / γ)
            =
          (2 * m / γ) *
            (1 - upperBandlimitedMultiplier (γ / T)) := by
        field_simp [hγ.ne', hT.ne']
        ring
      rw [hcalc]
      have hfac : 0 ≤ 2 * m / γ := by positivity
      calc
        (2 * m / γ) *
            (1 - upperBandlimitedMultiplier (γ / T))
          ≤
        (2 * m / γ) * (6 * (γ / T) ^ 2) :=
          mul_le_mul_of_nonneg_left hloss hfac
        _ = 12 * m * γ / T ^ 2 := by
          field_simp [hγ.ne', hT.ne']
          ring
    push_cast
    rw [mul_sum, ← Finset.sum_sub_distrib]
    calc
      ∑ s : ZetaCriticalZeroUpToHeight T,
          (2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im -
            (analyticOrderNatAt riemannZeta s.1 : ℝ) *
              (2 * upperBandlimitedMultiplier (s.1.im / T) / s.1.im))
        ≤
      ∑ s : ZetaCriticalZeroUpToHeight T,
        12 * (analyticOrderNatAt riemannZeta s.1 : ℝ) *
          s.1.im / T ^ 2 :=
        Finset.sum_le_sum fun s _ => hterm s
      _ ≤
        ∑ s : ZetaCriticalZeroUpToHeight T,
          12 * (analyticOrderNatAt riemannZeta s.1 : ℝ) *
            T / T ^ 2 := by
              apply Finset.sum_le_sum
              intro s _
              have hm :
                  0 ≤ 12 * (analyticOrderNatAt riemannZeta s.1 : ℝ) := by
                positivity
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left s.property.2.2.2 hm)
                (sq_nonneg T)
      _ =
        12 * (∑ s : ZetaCriticalZeroUpToHeight T,
          (analyticOrderNatAt riemannZeta s.1 : ℝ)) / T := by
            field_simp [hT.ne']
            ring
      _ = 12 * (criticalZeroCount T : ℝ) / T := by
            push_cast
            rfl

/-- Coarse logarithmic bound for the spline mass loss. -/
theorem criticalZeroSupport_splineMass_loss_log
    (Z : CriticalZeroCountSupport) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
        criticalReciprocalMass (faceHeight H) -
            (splineFaceWeightedPacket H).mass
          ≤ C * faceLogScale H := by
  refine ⟨12 * Z.Ccount, by positivity, Z.threshold, ?_⟩
  intro H hH
  let T := faceHeight H
  have hZT : (Z.threshold : ℝ) ≤ T := by
    dsimp [T, faceHeight]
    exact_mod_cast (hH.trans (Nat.le_add_right H 2))
  have hloss := (splineFaceMass_loss_le H).2
  have hcount := Z.count_upper T hZT
  have hT : 0 < T := faceHeight_pos H
  have hlog :
      1 + Real.log T = faceLogScale H := by
    symm
    exact faceLogScale_eq_one_add_log H
  calc
    criticalReciprocalMass T -
        (splineFaceWeightedPacket H).mass
      ≤ 12 * (criticalZeroCount T : ℝ) / T := hloss
    _ ≤
      12 * (Z.Ccount * T * (1 + Real.log T)) / T := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcount (by norm_num))
          hT.le
    _ = 12 * Z.Ccount * (1 + Real.log T) := by
        field_simp [hT.ne']
        ring
    _ = 12 * Z.Ccount * faceLogScale H := by rw [← hlog]

/--
The classical zero-count support supplies the sharp spline-face mass lower
bound at Montgomery's exact constant.
-/
theorem criticalZeroSupport_to_splineFaceMassSharpLower
    (Z : CriticalZeroCountSupport) :
    SplineFaceMassSharpLower := by
  obtain ⟨Dloss, hDloss, Nloss, hLoss⟩ :=
    criticalZeroSupport_splineMass_loss_log Z
  intro ε hε
  let D : ℝ := Z.Cmass + Dloss + 2 * montgomeryConstant
  have hD : 0 ≤ D := by
    have hc : 0 ≤ montgomeryConstant := montgomeryConstant_pos.le
    positivity
  have hscale :
      ∀ᶠ H : ℕ in atTop,
        D / ε ≤ faceLogScale H :=
    faceLogScale_tendsto_atTop.eventually
      (eventually_ge_atTop (D / ε))
  obtain ⟨Nscale, hNscale⟩ := eventually_atTop.1 hscale
  refine ⟨max Z.threshold (max Nloss Nscale), ?_⟩
  intro H hH
  let T := faceHeight H
  let L := faceLogScale H
  have hZ : (Z.threshold : ℝ) ≤ T := by
    dsimp [T, faceHeight]
    exact_mod_cast
      ((le_max_left Z.threshold _).trans hH |>.trans
        (Nat.le_add_right H 2))
  have hloss := hLoss H
    ((le_max_left Nloss Nscale).trans
      ((le_max_right Z.threshold _).trans hH))
  have hscaleH := hNscale H
    ((le_max_right Nloss Nscale).trans
      ((le_max_right Z.threshold _).trans hH))
  have hrecErr := Z.reciprocal_mass_error T hZ
  have hrecLow :
      (Real.log T) ^ 2 / (2 * Real.pi) -
          Z.Cmass * (1 + |Real.log T|)
        ≤ criticalReciprocalMass T := by
    have hlo := (abs_le.mp hrecErr).1
    linarith
  have hL :
      L = 1 + Real.log T := by
    dsimp [L, T]
    exact faceLogScale_eq_one_add_log H
  have hlognonneg :
      0 ≤ Real.log T := by
    exact Real.log_nonneg (faceHeight_ge_one H)
  have habslog :
      |Real.log T| = Real.log T := abs_of_nonneg hlognonneg
  have hmass :
      (splineFaceWeightedPacket H).mass ≥
        (Real.log T) ^ 2 / (2 * Real.pi) -
          (Z.Cmass + Dloss) * L := by
    rw [hL, habslog] at hrecLow
    have hLoss' :
        criticalReciprocalMass T -
            (splineFaceWeightedPacket H).mass
          ≤ Dloss * L := by
      simpa [T, L] using hloss
    linarith
  have hlog :
      Real.log T = L - 1 := by
    rw [hL]
    ring
  have hc :
      montgomeryConstant = 1 / (2 * Real.pi) := rfl
  rw [hlog, ← hc] at hmass
  have hDL :
      D ≤ ε * L := by
    have hLpos : 0 < L := faceLogScale_pos H
    exact (div_le_iff₀ hε).mp (by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
        using hscaleH)
  have htarget :
      (montgomeryConstant - ε) * L ^ 2 ≤
        montgomeryConstant * (L - 1) ^ 2 -
          (Z.Cmass + Dloss) * L := by
    have hL1 : 1 ≤ L := faceLogScale_ge_one H
    have hDdef :
        D = Z.Cmass + Dloss + 2 * montgomeryConstant := rfl
    nlinarith
  exact htarget.trans hmass

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
