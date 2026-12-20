import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Chebotarev.Spine.Count

/-!
# O02. A lower bound by Abel summation

Use the logarithmic integral itself. On [x,y] above 1 its increment
times log y is at least y - x. Thus the main term loses only the
initial two units, independently of the field and the final cutoff.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02

open MeasureTheory SplitPNT

theorem invLog_integrable {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume x y := by
  apply AntitoneOn.intervalIntegrable
  rw [Set.uIcc_of_le hxy]
  intro s hs t _ hst
  have hs1 : 1 < s := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (hx.trans hs.1)
  exact one_div_le_one_div_of_le (Real.log_pos hs1)
    (Real.log_le_log (zero_lt_one.trans hs1) hst)

/-- Lower rectangle on a single cell, with the exact continuous Li. -/
theorem li_increment {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y - x ≤ (liFromTwo y - liFromTwo x) * Real.log y := by
  have hy : 0 < Real.log y := Real.log_pos (by linarith)
  have he : liFromTwo y - liFromTwo x = ∫ t in x..y, 1 / Real.log t := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (invLog_integrable (le_refl 2) hx) (invLog_integrable hx hxy)
    unfold liFromTwo
    rw [← h, add_sub_cancel_left]
  rw [he, ← div_le_iff₀ hy]
  calc
    _ = ∫ _t in x..y, 1 / Real.log y := by
      rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on hxy intervalIntegrable_const
        (invLog_integrable hx hxy) ?_
      intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      exact one_div_le_one_div_of_le (Real.log_pos ht1)
        (Real.log_le_log (zero_lt_one.trans ht1) ht.2)

variable (K : Type) [Field K] [NumberField K]

/-- The factor d log p appears exactly once, including at a split prime
which is itself the new endpoint. -/
theorem weighted_step (n : ℕ) (hn : 2 ≤ n) :
    1 + (discrepancy K (n + 1) - discrepancy K n) *
        Real.log ((n + 1 : ℕ) : ℝ) ≤
      weighted K (n + 1) - weighted K n := by
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hxy : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_succ n)
  have hm := li_increment hx hxy
  have hd : ((n + 1 : ℕ) : ℝ) - n = 1 := by push_cast <;> ring
  rw [hd] at hm
  have hw : weighted K (n + 1) =
      weighted K n + degreeR K * hit K (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) := by
    unfold weighted
    rw [Finset.sum_range_succ _ (n + 1), weight_eq]
  rw [hw]
  unfold discrepancy
  rw [countLT_succ K (n + 1)]
  linarith only [hm]

/-- For a fixed terminal index N, B is a common bound for all prefixes.
The sign of E(n) - B pays for log(n+1) - log n. -/
theorem abel_prefix {N : ℕ} {B : ℝ}
    (upper : ∀ n : ℕ, 2 ≤ n → n ≤ N → discrepancy K n ≤ B)
    (n : ℕ) (hn : 2 ≤ n) (hnN : n ≤ N) :
    (n : ℝ) - 2 + (discrepancy K n - B) * Real.log (n : ℝ) ≤ weighted K n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hp : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) := by norm_num
    have he := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (upper 2 le_rfl hnN)) (Real.log_nonneg hp)
    have hw := weighted_nonneg K 2
    have h2 : ((2 : ℕ) : ℝ) - 2 = 0 := by norm_num
    rw [h2, zero_add]
    exact he.trans hw
  | succ n hn ih =>
    have hn' := (Nat.le_succ n).trans hnN
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog := Real.log_le_log hpos
      (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast (Nat.le_succ n))
    have hcost := mul_le_mul_of_nonpos_left hlog
      (sub_nonpos.mpr (upper n hn hn'))
    have hd : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast <;> ring
    linarith only [ih hn', weighted_step K n hn, hcost, hd]

/-- The two-sided unweighted error on the prefix gives a one-sided
weighted error at the endpoint with a factor 2 log N. -/
theorem abel_lower {N : ℕ} (hN : 2 ≤ N) {B : ℝ}
    (bound : ∀ n : ℕ, 2 ≤ n → n ≤ N → |discrepancy K n| ≤ B) :
    (N : ℝ) - 2 - 2 * B * Real.log (N : ℝ) ≤ weighted K N := by
  have hi := abel_prefix K (N := N) (B := B)
    (fun n hn h => (abs_le.mp (bound n hn h)).2) N hN le_rfl
  have lo := (abs_le.mp (bound N hN le_rfl)).1
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hcost := mul_le_mul_of_nonneg_right lo (Real.log_nonneg h1)
  linarith only [hi, hcost]

end Secondgen.Admission.OddURH.O02

end
