import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePrimeTail
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.PrimeSums

/-!
The Euler logarithms agree at all but finitely many primes. Absolute
convergence of their difference to the right of 1/2 also controls the
logarithmically weighted difference there. Neither individual series
is required to converge in that half-plane.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

/-- A Riesz weight has modulus at most one. Recover the undivided
coefficient of the L-series at a cost of at most N^a. -/
private theorem weighted_re_bound {f : ℕ → ℂ} (hf : f 0 = 0)
    {a : ℝ} (ha : 0 ≤ a) {n N : ℕ} (hn : n < N) (hN : 0 < N) :
    |(1 - (n : ℝ) / (N : ℝ)) * (f n).re| ≤
      ‖LSeries.term f (a : ℂ) n‖ * (N : ℝ) ^ a := by
  by_cases hn0 : n = 0
  · simp [hn0, hf]
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn.le
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hw : 0 ≤ 1 - (n : ℝ) / (N : ℝ) :=
    sub_nonneg.mpr ((div_le_one hNp).mpr hnN)
  have hw' : 1 - (n : ℝ) / (N : ℝ) ≤ 1 :=
    sub_le_self _ (div_nonneg hnp.le hNp.le)
  rw [abs_mul, abs_of_nonneg hw]
  calc
    _ ≤ |(f n).re| := mul_le_of_le_one_left (abs_nonneg _) hw'
    _ ≤ ‖f n‖ := Complex.abs_re_le_norm _
    _ = ‖LSeries.term f (a : ℂ) n‖ * (n : ℝ) ^ a := by
      rw [LSeries.norm_term_eq, if_neg hn0, Complex.ofReal_re,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hnp a).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnp.le hnN ha) (norm_nonneg _)

/-- Prime matching at exponent one suffices for every fixed exponent
strictly above 1/2. The constant may depend on the pair and the exponent. -/
theorem prime_match_riesz {u v : ℕ → ℂ} (h : WX01.PrimeMatch u v 2)
    {a : ℝ} (ha : 1/2 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      |SplitPNT.riesz (fun n => (LSeries.logMul u n).re) N -
       SplitPNT.riesz (fun n => (LSeries.logMul v n).re) N| ≤ C * (N : ℝ)^a := by
  let f := LSeries.logMul (u - v)
  have hf : f 0 = 0 := by simp [f, LSeries.logMul]
  have hab : (1 / ((2 : ℕ) : ℝ) : ℝ) < (a : ℂ).re := by simpa using ha
  have hs : LSeriesSummable f (a : ℂ) :=
    LSeriesSummable_logMul_of_lt_re (f := u - v) (s := (a : ℂ))
      ((h.abscissa (by norm_num)).trans_lt (EReal.coe_lt_coe_iff.mpr hab))
  have summ : Summable (fun n => ‖LSeries.term f (a : ℂ) n‖) :=
    summable_norm_iff.mpr hs
  refine ⟨∑' n, ‖LSeries.term f (a : ℂ) n‖, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro N hN
  unfold SplitPNT.riesz
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (summ.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _))
    (Real.rpow_nonneg (Nat.cast_nonneg N) a))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro n hn
  have he : f n = LSeries.logMul u n - LSeries.logMul v n := by
    simp only [f, LSeries.logMul, Pi.sub_apply, mul_sub]
  rw [← mul_sub, ← Complex.sub_re, ← he]
  exact weighted_re_bound hf (show 0 ≤ a by linarith) (Finset.mem_range.mp hn) hN

end Secondgen.Admission.OddURH.O02Riesz

end
