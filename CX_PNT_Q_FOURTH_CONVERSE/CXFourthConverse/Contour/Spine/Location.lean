import CXFourthConverse.Contour.Spine.Basic

/-! Zeta zeros in the left half-plane and the two boundary estimates for ζ′/ζ. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

/-- In the nonpositive half-plane the zeros come from the reciprocal real gamma factor. -/
theorem trivial_of_nonpos (s : ℂ) (hs : s.re ≤ 0) (hz : riemannZeta s = 0) :
    ∃ j : ℕ, s = triv j := by
  have h0 : s ≠ 0 := by
    intro h
    rw [h, riemannZeta_zero] at hz
    norm_num at hz
  have hC := GlobalTheory.completedLFunction_ne_zero_of_re_nonpos
    (χ := (1 : DirichletCharacter ℂ 1)) DirichletCharacter.isPrimitive_one_level_one
    hs (Or.inl h0)
  rw [DirichletCharacter.completedLFunction_modOne_eq] at hC
  rw [riemannZeta_def_of_ne_zero h0] at hz
  have hG : Complex.Gammaℝ s = 0 := by
    by_contra hn
    exact div_ne_zero hC hn hz
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hG
  cases n with
  | zero => exact (h0 (by simpa using hn)).elim
  | succ j =>
    refine ⟨j, ?_⟩
    rw [hn, triv, Nat.cast_succ, neg_mul]

/-- Absolute convergence on the line Re s = 3/2 bounds the entire right half-plane. -/
theorem right_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, 3/2 ≤ s.re → ‖zD s‖ ≤ B := by
  let a : ℕ → ℂ := fun n => ArithmeticFunction.vonMangoldt n
  let c : ℂ := ((3/2 : ℝ) : ℂ)
  have hc : 1 < c.re := by norm_num [c]
  have hmass : Summable (fun n => ‖LSeries.term a c n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt hc)
  refine ⟨∑' n, ‖LSeries.term a c n‖, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro s hs
  have hcs : c.re ≤ s.re := by simpa [c] using hs
  have hs1 : 1 < s.re := hc.trans_le hcs
  have hsum : Summable (fun n => ‖LSeries.term a s n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt hs1)
  have he : LSeries a s = -zD s := by
    rw [zD, ← neg_div]
    exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1
  rw [← norm_neg (zD s), ← he]
  unfold LSeries
  exact (norm_tsum_le_tsum_norm hsum).trans
    (Summable.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re a hcs) hsum hmass)

private theorem half_dist {s w : ℂ} (hs : s.re = -(1/2 : ℝ)) (hw : riemannZeta w = 0) :
    1/2 ≤ ‖s - w‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm (s - w))
  rw [Complex.sub_re, hs]
  rcases le_or_gt w.re 0 with h | h
  · obtain ⟨j, rfl⟩ := trivial_of_nonpos w h hw
    have hr : triv j = ((-2 * ((j : ℝ) + 1) : ℝ) : ℂ) := by simp [triv]
    rw [hr, Complex.ofReal_re]
    refine le_trans ?_ (le_abs_self _)
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · refine le_trans ?_ (neg_le_abs _)
    linarith

/-- On Re s = -1/2 each nearby zero contributes at most twice its multiplicity.
The pole at one contributes at most 2/3, including at height zero. -/
theorem half_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, s.re = -(1/2 : ℝ) → ‖zD s‖ ≤ B * Real.log (|s.im| + 2) := by
  classical
  obtain ⟨C, hC, H⟩ := GlobalTheory.ZetaWide.main
  refine ⟨3 * C + 1, by positivity, ?_⟩
  intro s hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs
    norm_num at hs
  have hz : riemannZeta s ≠ 0 := by
    intro h
    have hd := half_dist hs h
    norm_num at hd
  obtain ⟨hfin, hcnt, hbd⟩ := H s (by rw [hs]; norm_num) (by rw [hs]; norm_num) hs1 hz
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hcnt hbd
  let G := ∑ w ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta w : ℂ) / (s - w)
  have hG : ‖G‖ ≤ 2 * (C * Real.log (|s.im| + 2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcnt (by norm_num : (0 : ℝ) ≤ 2))
    rw [Finset.mul_sum]
    unfold G
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw => ?_)
    have hd := half_dist (w := w) hs (hfin.mem_toFinset.mp hw).2.2
    have hp : 0 < ‖s - w‖ := by linarith
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hp]
    calc
      _ = 2 * (analyticOrderNatAt riemannZeta w : ℝ) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have hinv : ‖1 / (s - 1)‖ ≤ 2 / 3 := by
    have hd : (3 / 2 : ℝ) ≤ ‖s - 1‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, hs, Complex.one_re]
      norm_num
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  have hlog : 2 / 3 ≤ Real.log (|s.im| + 2) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith [abs_nonneg s.im]))
    linarith [Real.log_two_gt_d9]
  change ‖zD s + 1 / (s - 1) - G‖ ≤ C * Real.log (|s.im| + 2) at hbd
  have he : zD s = (zD s + 1 / (s - 1) - G) + G - 1 / (s - 1) := by ring
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hbd hG)) hinv).trans ?_)
  linear_combination hlog

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

end
