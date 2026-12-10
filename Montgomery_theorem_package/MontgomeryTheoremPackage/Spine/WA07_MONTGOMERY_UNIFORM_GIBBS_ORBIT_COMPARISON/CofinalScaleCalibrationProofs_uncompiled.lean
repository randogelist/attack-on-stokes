import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CofinalSlackPrimeReceivers_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceScaleCalibration_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceNegativeScaleCalibration_uncompiled

set_option autoImplicit false
noncomputable section

open Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Positive critical-scale calibration is uniform for all sufficiently large
face slacks.  This is theoremic: the only new ingredient beyond the existing
fixed-slack proof is antitonicity of faceTimeExponent.
-/
theorem faceLowerCriticalScaleCalibrationCofinal :
    FaceLowerCriticalScaleCalibrationCofinal := by
  intro ε hε
  let c := montgomeryConstant
  have hc : 0 < c := by
    dsimp [c]
    exact montgomeryConstant_pos
  let s : ℝ := min (1 / 4 : ℝ) (ε / (8 * (c + 1)))
  have hs : 0 < s := by
    dsimp [s]
    apply lt_min
    · norm_num
    · positivity
  have hs1 : s ≤ 1 / 4 := by
    dsimp [s]
    exact min_le_left _ _
  have hsε : s ≤ ε / (8 * (c + 1)) := by
    dsimp [s]
    exact min_le_right _ _
  let η : ℝ := min (c / 12) (ε / 12)
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min (by positivity) (by positivity)
  have hηc : η ≤ c / 12 := by
    dsimp [η]
    exact min_le_left _ _
  have hηε : η ≤ ε / 12 := by
    dsimp [η]
    exact min_le_right _ _
  obtain ⟨slack₀, hslack₀⟩ :=
    exists_faceTimeExponent_lt_one_add
      (show 0 < s / 2 by positivity)
  refine ⟨slack₀, η, hη, 2, ?_⟩
  intro slack H hslack hH t r ht hrlo hrhi hErr
  have hexpMono :
      faceTimeExponent slack ≤ faceTimeExponent slack₀ :=
    faceTimeExponent_antitone hslack
  have hexpSmall :
      faceTimeExponent slack < 1 + s / 2 :=
    hexpMono.trans_lt hslack₀
  have hll :=
    faceNearby_loglog_upper slack
      (δ := s / 2) (by positivity)
      (show 2 ≤ H from hH) ht hrlo hrhi
  have ha :
      faceTimeExponent slack + s / 2 < 1 + s := by
    linarith
  have hL : 0 < faceLogScale H := faceLogScale_pos H
  have hqUpper :
      Real.log (Real.log r) ≤
        (1 + s) * faceLogScale H := by
    exact hll.trans
      (mul_le_mul_of_nonneg_right (le_of_lt ha) hL.le)
  have hr1 : 1 < r := by
    have ht1 := faceBlockTimeLower slack H t
      (by exact hH) ht
    linarith
  have hrExp : Real.exp 1 < r := by
    have hT4 : (4 : ℝ) ≤ faceHeight H := by
      unfold faceHeight
      exact_mod_cast (show 4 ≤ H + 2 by omega)
    have hY :
        Real.exp 4 ≤ faceBlockY slack H := by
      unfold faceBlockY
      apply Real.exp_le_exp.mpr
      have hbase : (1 : ℝ) ≤ faceHeight H := by linarith
      have hexp : (1 : ℝ) ≤ faceTimeExponent slack := by
        linarith [faceTimeExponent_gt_one slack]
      have hp := Real.rpow_le_rpow_of_exponent_le hbase hexp
      simpa [Real.rpow_one] using hT4.trans hp
    rw [uIoo_of_lt (positiveFaceRequest slack H).left_lt_right] at ht
    have htlo :
        faceBlockY slack H - 1 < t := by
      exact ht.1
    have hExp4 :
        Real.exp 1 + 1 < Real.exp 4 := by
      have h13 : (1 : ℝ) < 4 := by norm_num
      have hmon := Real.exp_lt_exp.mpr h13
      linarith [Real.exp_one_gt_two]
    have htlarge : 2 * Real.exp 1 < t := by
      linarith
    exact lt_of_lt_of_le
      (by linarith)
      hrlo
  have hloglogpos :
      0 < Real.log (Real.log r) := by
    have hlogr : 1 < Real.log r := by
      exact (Real.lt_log_iff_exp_lt (lt_trans zero_lt_one hr1)).2 hrExp
    exact Real.log_pos hlogr
  have hNormEq := actualPrimeNormalization r hr1
  rw [hNormEq]
  have hLsq : 0 < (faceLogScale H) ^ 2 := sq_pos_of_pos hL
  have hqsq :
      (Real.log (Real.log r)) ^ 2 ≤
        ((1 + s) * faceLogScale H) ^ 2 :=
    pow_le_pow_left₀ hloglogpos.le hqUpper 2
  have hnumpos :
      0 ≤ (c - 3 * η) * (faceLogScale H) ^ 2 := by
    have hcη : 0 ≤ c - 3 * η := by
      nlinarith [hηc]
    positivity
  have hdiv :
      (c - 3 * η) / (1 + s) ^ 2 ≤
        actualLogPrimeError r /
          (Real.log (Real.log r)) ^ 2 := by
    have hdenpos :
        0 < (Real.log (Real.log r)) ^ 2 :=
      sq_pos_of_pos hloglogpos
    have hbigden :
        0 < ((1 + s) * faceLogScale H) ^ 2 := by
      positivity
    have hfirst :
        (c - 3 * η) / (1 + s) ^ 2 =
          ((c - 3 * η) * (faceLogScale H) ^ 2) /
            (((1 + s) * faceLogScale H) ^ 2) := by
      field_simp [hL.ne']
      ring
    rw [hfirst]
    exact
      (div_le_div_of_nonneg_left hnumpos hbigden hqsq).trans
        (div_le_div_of_nonneg_right hErr hdenpos.le)
  have htarget :
      c - ε ≤ (c - 3 * η) / (1 + s) ^ 2 := by
    by_cases hce : c ≤ ε
    · have hright : 0 ≤ (c - 3 * η) / (1 + s) ^ 2 := by
        have hcη : 0 ≤ c - 3 * η := by nlinarith [hηc]
        positivity
      linarith
    · have hec : ε < c := lt_of_not_ge hce
      have hs0 : 0 ≤ s := hs.le
      have hsle1 : s ≤ 1 := by linarith
      have hsq : (1 + s) ^ 2 ≤ 1 + 3 * s := by
        nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hsle1)]
      have hcs :
          3 * c * s ≤ 3 * ε / 8 := by
        have hc1 : 0 < c + 1 := by linarith
        have hh := mul_le_mul_of_nonneg_left hsε (3 * c)
          (by positivity)
        have hcfrac : c / (c + 1) ≤ 1 := by
          exact (div_le_one hc1).2 (by linarith)
        calc
          3 * c * s
            ≤ 3 * c * (ε / (8 * (c + 1))) := hh
          _ = (3 * ε / 8) * (c / (c + 1)) := by
            field_simp [hc1.ne']
            ring
          _ ≤ 3 * ε / 8 := by
            exact mul_le_of_le_one_right (by positivity) hcfrac
      have hetaLoss : 3 * η ≤ ε / 4 := by
        linarith [hηε]
      have hmul :
          (c - ε) * (1 + s) ^ 2 ≤ c - 3 * η := by
        have hce0 : 0 ≤ c - ε := by linarith
        calc
          (c - ε) * (1 + s) ^ 2
            ≤ (c - ε) * (1 + 3 * s) :=
              mul_le_mul_of_nonneg_left hsq hce0
          _ ≤ c - ε + 3 * c * s := by
              ring_nf
              nlinarith
          _ ≤ c - 3 * η := by
              nlinarith
      have hden : 0 < (1 + s) ^ 2 := by positivity
      exact (le_div_iff₀ hden).2 hmul
  exact htarget.trans hdiv

/--
Negative triple-time critical-scale calibration is likewise uniform for all
sufficiently large face slacks.
-/
theorem faceNegativeTripleCriticalScaleCalibrationCofinal :
    FaceNegativeTripleCriticalScaleCalibrationCofinal := by
  intro ε hε
  let c := montgomeryConstant
  have hc : 0 < c := by
    dsimp [c]
    exact montgomeryConstant_pos
  let s : ℝ := min (1 / 4 : ℝ) (ε / (8 * (c + 1)))
  have hs : 0 < s := by
    dsimp [s]
    apply lt_min
    · norm_num
    · positivity
  have hs1 : s ≤ 1 / 4 := by
    dsimp [s]
    exact min_le_left _ _
  have hsε : s ≤ ε / (8 * (c + 1)) := by
    dsimp [s]
    exact min_le_right _ _
  let η : ℝ := min (c / 12) (ε / 12)
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min (by positivity) (by positivity)
  have hηc : η ≤ c / 12 := by
    dsimp [η]
    exact min_le_left _ _
  have hηε : η ≤ ε / 12 := by
    dsimp [η]
    exact min_le_right _ _
  obtain ⟨slack₀, hslack₀⟩ :=
    exists_faceTimeExponent_lt_one_add
      (show 0 < s / 2 by positivity)
  refine ⟨slack₀, η, hη, 2, ?_⟩
  intro slack H hslack hH t r ht hrlo hrhi hErr
  have hexpMono :
      faceTimeExponent slack ≤ faceTimeExponent slack₀ :=
    faceTimeExponent_antitone hslack
  have hexpSmall :
      faceTimeExponent slack < 1 + s / 2 :=
    hexpMono.trans_lt hslack₀
  have hll :=
    faceTripleNearby_loglog_upper slack
      (δ := s / 2) (by positivity)
      (show 2 ≤ H from hH) ht hrlo hrhi
  have ha :
      faceTimeExponent slack + s / 2 < 1 + s := by
    linarith
  have hL : 0 < faceLogScale H := faceLogScale_pos H
  have hqUpper :
      Real.log (Real.log r) ≤
        (1 + s) * faceLogScale H :=
    hll.trans
      (mul_le_mul_of_nonneg_right (le_of_lt ha) hL.le)
  have ht1 := faceBlockTimeLower slack H t hH ht
  have hr1 : 1 < r := by
    linarith
  have hloglogpos :
      0 < Real.log (Real.log r) := by
    have hT4 : (4 : ℝ) ≤ faceHeight H := by
      unfold faceHeight
      exact_mod_cast (show 4 ≤ H + 2 by omega)
    have hY :
        Real.exp 4 ≤ faceBlockY slack H := by
      unfold faceBlockY
      apply Real.exp_le_exp.mpr
      have hbase : (1 : ℝ) ≤ faceHeight H := by linarith
      have hexp : (1 : ℝ) ≤ faceTimeExponent slack := by
        linarith [faceTimeExponent_gt_one slack]
      have hp := Real.rpow_le_rpow_of_exponent_le hbase hexp
      simpa [Real.rpow_one] using hT4.trans hp
    rw [uIoo_of_lt (positiveFaceRequest slack H).left_lt_right] at ht
    have htlo :
        faceBlockY slack H - 1 < t := ht.1
    have hExp4 :
        Real.exp 1 + 1 < Real.exp 4 := by
      have h13 : (1 : ℝ) < 4 := by norm_num
      have hmon := Real.exp_lt_exp.mpr h13
      linarith [Real.exp_one_gt_two]
    have hrExp : Real.exp 1 < r := by
      linarith
    have hlogr : 1 < Real.log r :=
      (Real.lt_log_iff_exp_lt (lt_trans zero_lt_one hr1)).2 hrExp
    exact Real.log_pos hlogr
  have hNormEq := actualPrimeNormalization r hr1
  rw [hNormEq]
  have hqsq :
      (Real.log (Real.log r)) ^ 2 ≤
        ((1 + s) * faceLogScale H) ^ 2 :=
    pow_le_pow_left₀ hloglogpos.le hqUpper 2
  have hA : 0 ≤ c - 3 * η := by
    nlinarith [hηc]
  have hden :
      0 < (Real.log (Real.log r)) ^ 2 :=
    sq_pos_of_pos hloglogpos
  have hbigden :
      0 < ((1 + s) * faceLogScale H) ^ 2 := by
    positivity
  have hupper :
      actualLogPrimeError r /
          (Real.log (Real.log r)) ^ 2
        ≤
      -(c - 3 * η) / (1 + s) ^ 2 := by
    have hneg :
        actualLogPrimeError r ≤
          -((c - 3 * η) * (faceLogScale H) ^ 2) := by
      simpa [neg_mul] using hErr
    have hfirst :
        -((c - 3 * η) * (faceLogScale H) ^ 2) /
            (Real.log (Real.log r)) ^ 2
          ≤
        -((c - 3 * η) * (faceLogScale H) ^ 2) /
            (((1 + s) * faceLogScale H) ^ 2) := by
      exact div_le_div_of_nonpos_left
        (by positivity) hden.le hqsq
    have heq :
        -((c - 3 * η) * (faceLogScale H) ^ 2) /
            (((1 + s) * faceLogScale H) ^ 2)
          =
        -(c - 3 * η) / (1 + s) ^ 2 := by
      field_simp [faceLogScale_pos H |>.ne']
      ring
    exact
      (div_le_div_of_nonneg_right hneg hden.le).trans
        (hfirst.trans_eq heq)
  have htarget :
      (c - 3 * η) / (1 + s) ^ 2 ≥ c - ε := by
    by_cases hce : c ≤ ε
    · have hright : 0 ≤ (c - 3 * η) / (1 + s) ^ 2 := by
        positivity
      linarith
    · have hec : ε < c := lt_of_not_ge hce
      have hs0 : 0 ≤ s := hs.le
      have hsle1 : s ≤ 1 := by linarith
      have hsq : (1 + s) ^ 2 ≤ 1 + 3 * s := by
        nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hsle1)]
      have hcs :
          3 * c * s ≤ 3 * ε / 8 := by
        have hc1 : 0 < c + 1 := by linarith
        have hh := mul_le_mul_of_nonneg_left hsε (3 * c)
          (by positivity)
        have hcfrac : c / (c + 1) ≤ 1 :=
          (div_le_one hc1).2 (by linarith)
        calc
          3 * c * s
            ≤ 3 * c * (ε / (8 * (c + 1))) := hh
          _ = (3 * ε / 8) * (c / (c + 1)) := by
            field_simp [hc1.ne']
            ring
          _ ≤ 3 * ε / 8 :=
            mul_le_of_le_one_right (by positivity) hcfrac
      have hetaLoss : 3 * η ≤ ε / 4 := by
        linarith [hηε]
      have hmul :
          (c - ε) * (1 + s) ^ 2 ≤ c - 3 * η := by
        have hce0 : 0 ≤ c - ε := by linarith
        calc
          (c - ε) * (1 + s) ^ 2
            ≤ (c - ε) * (1 + 3 * s) :=
              mul_le_mul_of_nonneg_left hsq hce0
          _ ≤ c - ε + 3 * c * s := by
              ring_nf
              nlinarith
          _ ≤ c - 3 * η := by
              nlinarith
      have hden2 : 0 < (1 + s) ^ 2 := by positivity
      exact (le_div_iff₀ hden2).2 hmul
  linarith

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
