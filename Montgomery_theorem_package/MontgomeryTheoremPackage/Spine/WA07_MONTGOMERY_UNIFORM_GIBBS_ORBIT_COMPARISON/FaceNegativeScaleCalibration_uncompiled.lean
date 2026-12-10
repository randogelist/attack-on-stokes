import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeNegativeReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceScaleCalibration_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeLowerElementary_uncompiled
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
noncomputable section

open Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

theorem log_twelve_lt_three :
    Real.log 12 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  have h3 :
      Real.exp 3 =
        Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [show (3 : ℝ) = (1 + 1) + 1 by norm_num,
      Real.exp_add, Real.exp_add]
  rw [h3]
  nlinarith

/-- Double-log scale bound for points near the cubic triple time. -/
theorem faceTripleNearby_loglog_upper
    (slack : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {H : ℕ} (hH : 2 ≤ H)
    {t r : ℝ}
    (ht : t ∈ uIoo
      (positiveFaceRequest slack H).left
      (positiveFaceRequest slack H).right)
    (hrlo : (3 * t) / 2 ≤ r)
    (hrhi : r ≤ 3 * (3 * t) / 2) :
    Real.log (Real.log r) ≤
      (faceTimeExponent slack + δ) * faceLogScale H := by
  let T := faceHeight H
  let a := faceTimeExponent slack
  let Y := faceBlockY slack H
  have hT4 : (4 : ℝ) ≤ T := by
    dsimp [T, faceHeight]
    exact_mod_cast (show 4 ≤ H + 2 by omega)
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have ha1 : 1 < a := by
    dsimp [a]
    exact faceTimeExponent_gt_one slack
  have hTa :
      T ≤ Real.rpow T a := by
    have hp :=
      Real.rpow_le_rpow_of_exponent_le hT1 (le_of_lt ha1)
    simpa [Real.rpow_one] using hp
  have hY4 : 4 < Y := by
    have hexp4 : 4 < Real.exp 4 := by
      have he := Real.exp_one_gt_two
      have he2 :
          Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have h4e2 : 4 < Real.exp 2 := by
        rw [he2]
        nlinarith
      exact h4e2.trans_le
        (Real.exp_le_exp.mpr (by linarith [hTa]))
    dsimp [Y, faceBlockY]
    exact hexp4.trans_le (Real.exp_le_exp.mpr hTa)
  rw [uIoo_of_lt (positiveFaceRequest slack H).left_lt_right] at ht
  have htUpper :
      t < 2 * Y + 1 := by
    change t < 2 * faceBlockY slack H + 1 at ht
    simpa [Y] using ht.2
  have htLower :
      Y - 1 < t := by
    change faceBlockY slack H - 1 < t at ht
    simpa [Y] using ht.1
  have hr1 : 1 < r := by
    have : 3 < t := by linarith
    linarith
  have hr12 : r < 12 * Y := by
    linarith
  have hYpos : 0 < Y := lt_trans (by norm_num) hY4
  have hlogr :
      Real.log r ≤ Real.log (12 * Y) :=
    Real.log_le_log (lt_trans zero_lt_one hr1) hr12.le
  have hlogY :
      Real.log Y = Real.rpow T a := by
    dsimp [Y, T, a]
    exact log_faceBlockY slack H
  rw [Real.log_mul (by norm_num : (12 : ℝ) ≠ 0) hYpos.ne',
    hlogY] at hlogr
  have hpowMono :
      Real.rpow T a ≤ Real.rpow T (a + δ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hpowT :
      T ≤ Real.rpow T (a + δ) := by
    have hp :=
      Real.rpow_le_rpow_of_exponent_le hT1
        (by linarith [ha1, hδ] : (1 : ℝ) ≤ a + δ)
    simpa [Real.rpow_one] using hp
  have hlog12 :
      Real.log 12 ≤ Real.rpow T (a + δ) := by
    linarith [log_twelve_lt_three]
  have hsum :
      Real.log 12 + Real.rpow T a ≤
        2 * Real.rpow T (a + δ) := by
    linarith
  have hexpcoef :
      2 < Real.exp (a + δ) :=
    Real.exp_one_gt_two.trans_le
      (Real.exp_le_exp.mpr (by linarith))
  have hpowpos :
      0 < Real.rpow T (a + δ) :=
    Real.rpow_pos_of_pos hTpos _
  have hsumexp :
      Real.log 12 + Real.rpow T a <
        Real.exp (a + δ) * Real.rpow T (a + δ) :=
    hsum.trans_lt (mul_lt_mul_of_pos_right hexpcoef hpowpos)
  have hexact :
      Real.exp ((a + δ) * (1 + Real.log T)) =
        Real.exp (a + δ) * Real.rpow T (a + δ) := by
    rw [mul_add, mul_one, Real.exp_add,
      Real.rpow_def_of_pos hTpos]
    congr 2
    ring
  have hlogrExp :
      Real.log r <
        Real.exp ((a + δ) * (1 + Real.log T)) := by
    rw [hexact]
    exact hlogr.trans_lt hsumexp
  have hlogrpos : 0 < Real.log r := Real.log_pos hr1
  have hll :
      Real.log (Real.log r) <
        (a + δ) * (1 + Real.log T) :=
    (Real.log_lt_iff_lt_exp hlogrpos).2 hlogrExp
  have hscale :
      faceLogScale H = 1 + Real.log T := by
    dsimp [T]
    exact faceLogScale_eq_one_add_log H
  rw [hscale]
  exact le_of_lt hll

/-- Triple-time nearby points are cofinal without a new asymptotic argument. -/
theorem faceTripleBlockPrimeCofinality :
    FaceTripleBlockPrimeCofinality := by
  intro slack X
  obtain ⟨N, hN⟩ := faceBlockPrimeCofinality slack X
  refine ⟨N, ?_⟩
  intro H hH t r ht hr
  have ht1 := faceBlockTimeLower slack H t
    (by
      unfold positiveFaceActive
      have := faceHeight_ge_two H
      omega)
    ht
  have hhalf : t / 2 ≤ r := by
    linarith
  exact hN H hH t r ht hhalf

/-- Sharp negative scale calibration for the cubic triple-time receiver. -/
theorem faceNegativeTripleCriticalScaleCalibration :
    FaceNegativeTripleCriticalScaleCalibration := by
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
  obtain ⟨slack, hslack⟩ :=
    exists_faceTimeExponent_lt_one_add
      (show 0 < s / 2 by positivity)
  refine ⟨slack, η, hη, 2, ?_⟩
  intro H hH t r ht hrlo hrhi hErr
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
    -- Triple time lies far inside the large face block.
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
