import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.BandlimitedWavelet_uncompiled
import MontgomeryTheoremPackage.Spine.WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.SUB_PACKAGE_MAIN_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
On [0,1] the compact cubic B-spline multiplier is dominated by twice the
triangular Fejer multiplier.  This is the deterministic comparison needed to
reuse a WA05 Fejer phase hit in the smoother Li_81 receiver.
-/
theorem upperBandlimitedMultiplier_le_two_fejer
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    upperBandlimitedMultiplier v ≤ 2 * (1 - v) := by
  unfold upperBandlimitedMultiplier cubicBSplineProfile
  have habs : |2 * v| = 2 * v := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hv0)]
  rw [habs]
  by_cases hhalf : v ≤ 1 / 2
  · have h1 : 2 * v ≤ 1 := by linarith
    rw [if_pos h1]
    have hpoly :
        0 ≤
          2 * (1 - v) -
            (1 - (3 / 2 : ℝ) * (2 * v) ^ 2 +
              (3 / 4 : ℝ) * (2 * v) ^ 3) := by
      have hs : 0 ≤ (3 * v - 1) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  · have hgt : 1 < 2 * v := by linarith
    have hnot1 : ¬ 2 * v ≤ 1 := not_le.mpr hgt
    rw [if_neg hnot1]
    have h2 : 2 * v ≤ 2 := by linarith
    rw [if_pos h2]
    have hu : 0 ≤ 1 - v := by linarith
    have hu1 : 1 - v ≤ 1 := by linarith
    have hcub : (1 - v) ^ 3 ≤ 1 - v := by
      nlinarith [mul_nonneg (sq_nonneg (1 - v)) (sub_nonneg.mpr hu1)]
    calc
      (1 / 4 : ℝ) * (2 - 2 * v) ^ 3
        = 2 * (1 - v) ^ 3 := by ring
      _ ≤ 2 * (1 - v) := by nlinarith

/--
Cubic-B-spline positive-face packet.  The multiplier has compact frequency
support and corresponds to a nonnegative quartic-sinc time kernel.
-/
noncomputable def splineFaceWeightedPacket (H : ℕ) : WeightedPhasePacket := by
  let T := faceHeight H
  let e := criticalZeroEquivFin T
  refine
    { n := Fintype.card (ZetaCriticalZeroUpToHeight T)
      frequency := fun i => (e.symm i).1.im
      weight := fun i =>
        let s := e.symm i
        let γ := s.1.im
        let m : ℝ := analyticOrderNatAt riemannZeta s.1
        m * (2 * upperBandlimitedMultiplier (γ / T) / γ)
      weight_nonneg := ?_ }
  intro i
  let s := e.symm i
  let γ := s.1.im
  let m : ℝ := analyticOrderNatAt riemannZeta s.1
  have hγ : 0 < γ := s.property.2.2.1
  have hT : 0 < T := by
    dsimp [T, faceHeight]
    positivity
  have hm : 0 ≤ m := by
    dsimp [m]
    positivity
  exact mul_nonneg hm
    (div_nonneg
      (mul_nonneg (by norm_num)
        (upperBandlimitedMultiplier_nonneg (γ / T)))
      hγ.le)

/-- Exact index equivalence for the spline face packet. -/
noncomputable def splineFaceIndexEquivZero (H : ℕ) :
    Fin (splineFaceWeightedPacket H).n ≃
      ZetaCriticalZeroUpToHeight (faceHeight H) := by
  simpa [splineFaceWeightedPacket] using
    (criticalZeroEquivFin (faceHeight H)).symm

@[simp] theorem splineFace_frequency_eq_zero_im
    (H : ℕ) (i : Fin (splineFaceWeightedPacket H).n) :
    (splineFaceWeightedPacket H).frequency i =
      (splineFaceIndexEquivZero H i).1.im := by
  simp [splineFaceWeightedPacket, splineFaceIndexEquivZero]

@[simp] theorem splineFace_weight_eq_zero_formula
    (H : ℕ) (i : Fin (splineFaceWeightedPacket H).n) :
    (splineFaceWeightedPacket H).weight i =
      (analyticOrderNatAt riemannZeta
        (splineFaceIndexEquivZero H i).1 : ℝ) *
      (2 * upperBandlimitedMultiplier
        ((splineFaceIndexEquivZero H i).1.im / faceHeight H) /
        (splineFaceIndexEquivZero H i).1.im) := by
  simp [splineFaceWeightedPacket, splineFaceIndexEquivZero]

/-- Spline weights are at most twice the canonical Fejer face weights. -/
theorem splineFace_weight_le_two_fejer
    (H : ℕ) (i : Fin (splineFaceWeightedPacket H).n) :
    (splineFaceWeightedPacket H).weight i ≤
      2 * (positiveFaceWeightedPacket H).weight
        ((positiveFaceIndexEquivZero H).symm
          (splineFaceIndexEquivZero H i)) := by
  let s := splineFaceIndexEquivZero H i
  let γ := s.1.im
  let T := faceHeight H
  let m : ℝ := analyticOrderNatAt riemannZeta s.1
  have hγ : 0 < γ := s.property.2.2.1
  have hγT : γ ≤ T := s.property.2.2.2
  have hT : 0 < T := faceHeight_pos H
  have hv0 : 0 ≤ γ / T := div_nonneg hγ.le hT.le
  have hv1 : γ / T ≤ 1 := (div_le_one hT).2 hγT
  have hm : 0 ≤ m := by
    dsimp [m]
    positivity
  have hmult :=
    upperBandlimitedMultiplier_le_two_fejer hv0 hv1
  simp [splineFaceWeightedPacket, splineFaceIndexEquivZero,
    positiveFace_weight_eq_zero_formula, s, γ, T, m]
  have hdiv :
      2 * upperBandlimitedMultiplier (γ / T) / γ ≤
        4 * (1 - γ / T) / γ := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmult (by norm_num)) hγ.le
  nlinarith [mul_le_mul_of_nonneg_left hdiv hm]

/--
A canonical WA05 Fejer defect witness automatically gives the smoother
quartic-sinc/B-spline defect witness with only a factor two loss.
-/
theorem splineFace_positiveDefect_le_two_fejer
    (H : ℕ) (t : ℝ) :
    (splineFaceWeightedPacket H).positiveDefect t ≤
      2 * (positiveFaceWeightedPacket H).positiveDefect t := by
  unfold WeightedPhasePacket.positiveDefect
  let eSpline := splineFaceIndexEquivZero H
  let eFejer := positiveFaceIndexEquivZero H
  rw [Fintype.sum_equiv eSpline
    (fun i : Fin (splineFaceWeightedPacket H).n =>
      (splineFaceWeightedPacket H).weight i *
        (1 + Real.sin ((splineFaceWeightedPacket H).frequency i * t)))
    (fun s : ZetaCriticalZeroUpToHeight (faceHeight H) =>
      (splineFaceWeightedPacket H).weight (eSpline.symm s) *
        (1 + Real.sin (s.1.im * t)))
    (fun i => by
      simp [eSpline, splineFaceIndexEquivZero, splineFaceWeightedPacket])]
  rw [Fintype.sum_equiv eFejer
    (fun i : Fin (positiveFaceWeightedPacket H).n =>
      (positiveFaceWeightedPacket H).weight i *
        (1 + Real.sin ((positiveFaceWeightedPacket H).frequency i * t)))
    (fun s : ZetaCriticalZeroUpToHeight (faceHeight H) =>
      (positiveFaceWeightedPacket H).weight (eFejer.symm s) *
        (1 + Real.sin (s.1.im * t)))
    (fun i => by
      simp [eFejer, positiveFace_frequency_eq_zero_im])]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  have hnon :
      0 ≤ 1 + Real.sin (s.1.im * t) := by
    linarith [Real.neg_one_le_sin (s.1.im * t)]
  exact mul_le_mul_of_nonneg_right
    (splineFace_weight_le_two_fejer H (eSpline.symm s))
    hnon

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage


/--
The same WA05 positive Fejer witness supplies the smoother negative-face
witness at triple time.  The constant is 2 from spline/Fejer domination
times 9 from the cubic sign-transfer identity.
-/
theorem splineFace_negativeDefect_triple_le_eighteen_fejer
    (H : ℕ) (t : ℝ) :
    (splineFaceWeightedPacket H).negativeDefect (3 * t) ≤
      18 * (positiveFaceWeightedPacket H).positiveDefect t := by
  calc
    (splineFaceWeightedPacket H).negativeDefect (3 * t)
      ≤ 9 * (splineFaceWeightedPacket H).positiveDefect t :=
        WeightedPhasePacket.negativeDefect_triple_le
          (splineFaceWeightedPacket H) t
    _ ≤ 9 * (2 *
        (positiveFaceWeightedPacket H).positiveDefect t) := by
          exact mul_le_mul_of_nonneg_left
            (splineFace_positiveDefect_le_two_fejer H t)
            (by norm_num)
    _ = 18 * (positiveFaceWeightedPacket H).positiveDefect t := by
          ring
