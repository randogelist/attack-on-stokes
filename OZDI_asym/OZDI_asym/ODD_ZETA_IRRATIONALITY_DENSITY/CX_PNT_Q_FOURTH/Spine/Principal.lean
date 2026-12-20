import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CX_PNT_Q_FOURTH.Spine.Readout

/-!
A one-sided prime mean on the fourth powers, at conductor one.
The Riesz comparison follows URHSplitPNT.Spine.FieldRow. We use the
actual modulus-one Euler logarithm, so no field tower, splitting
predicate, or imported prime reconstruction is needed as a premise.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth

open Filter Infrastructure SelectedRealization WX06 SplitPNT
open OverflowResidueRH
open scoped Topology

/-- Only the factor s - 1 is assigned to the pole row. -/
def principalPolar : Polar GrandReadout.Xi.object where
  B := onePole
  U := fun s => (1/2 : ℂ) * s * Complex.Gammaℝ s
  analytic := by
    intro s hs
    change 1/2 < s.re at hs
    have hn := Complex.Gammaℝ_ne_zero_of_re_pos (show 0 < s.re by linarith)
    have hg : AnalyticAt ℂ Complex.Gammaℝ s := by
      have hi : AnalyticAt ℂ (Complex.Gammaℝ)⁻¹ s :=
        Complex.differentiable_Gammaℝ_inv.analyticAt s
      have hh := hi.inv (inv_ne_zero hn)
      rw [inv_inv] at hh
      exact hh
    have hd : Differentiable ℂ (fun z : ℂ => (1/2 : ℂ) * z) :=
      differentiable_id.const_mul _
    exact (hd.analyticAt s).mul hg
  nz := by
    intro s hs
    have hp : 0 < s.re := by linarith
    have hn : s ≠ 0 := by
      intro he
      rw [he, Complex.zero_re] at hp
      exact lt_irrefl _ hp
    exact mul_ne_zero (mul_ne_zero (by norm_num) hn)
      (Complex.Gammaℝ_ne_zero_of_re_pos hp)
  germ := by
    refine Eventually.of_forall fun s => ?_
    change (1/2 : ℂ) * s * (s-1) * Complex.Gammaℝ s =
      ((1/2 : ℂ) * s * Complex.Gammaℝ s) * onePole.factor s
    have hp : onePole.factor s = s - 1 := by
      change (∏ _ : Fin 1, (s - 1)) = s - 1
      rw [Fin.prod_univ_one]
    rw [hp]
    ring

def primeWeight (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

private theorem log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  · have h : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    exact Real.log_nonneg (by exact_mod_cast h)

theorem weight_upper :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, primeWeight n ≤ D * Real.log (n : ℝ) := by
  refine ⟨1, zero_le_one, fun n => ?_⟩
  rw [one_mul, primeWeight]
  split
  · exact le_rfl
  · exact log_nat_nonneg n

private theorem coeff_nonneg (n : ℕ) :
    0 ≤ (GrandReadout.Xi.label.coeff n).re := by
  by_cases h : GrandReadout.Xi.label.coeff n = 0
  · simp [h]
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp
    (GrandReadout.Xi.coeff_support n h)
  have he : GrandReadout.Xi.label.coeff (p^k) = ((1 / (k : ℝ) : ℝ) : ℂ) := by
    rw [GrandReadout.Xi.coeff_power hp hk, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast]
  rw [he, Complex.ofReal_re]
  positivity

theorem weight_le (n : ℕ) :
    primeWeight n ≤ (LSeries.logMul GrandReadout.Xi.label.coeff n).re := by
  have hp : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hl : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hp, Complex.ofReal_natCast]
  rw [LSeries.logMul, hl, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, primeWeight]
  by_cases hn : n.Prime
  · have he : GrandReadout.Xi.label.coeff n = 1 := by
      simpa using GrandReadout.Xi.coeff_power hn (show 0 < (1 : ℕ) by decide)
    simp [hn, he]
  · rw [if_neg hn]
    exact mul_nonneg (log_nat_nonneg n) (coeff_nonneg n)

/-- Fixed independently of any proof of the prime estimate. -/
def residual : ℕ → ℂ :=
  cumulative (LSeries.logMul GrandReadout.Xi.label.coeff - onePole.row)

theorem polar_error : principalPolar.error = residual := rfl

private theorem onePole_le_one (n : ℕ) : (onePole.row (n + 1)).re ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    have h : onePole.row 1 = 0 := by
      simpa [PoleList.mainTerm] using onePole.main_one
    simp [h]
  · simp [onePole_row (n + 1) (by omega)]

private theorem theta_sum_bound (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), primeWeight n) - (N : ℝ) ≤
      (residual N).re := by
  induction N with
  | zero => simp [primeWeight, residual, partial_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    change (∑ n ∈ Finset.range (N + 1), primeWeight n) + primeWeight (N+1) -
      ((N : ℝ) + 1) ≤ (residual (N+1)).re
    have hstep : residual (N + 1) - residual N =
        LSeries.logMul GrandReadout.Xi.label.coeff (N + 1) - onePole.row (N + 1) := by
      unfold residual
      rw [partial_step, Pi.sub_apply]
    have hs := congrArg Complex.re hstep
    simp only [Complex.sub_re] at hs
    linarith only [ih, hs, weight_le (N + 1), onePole_le_one N]

private theorem mean_index_le (N : ℕ) :
    (∑ k ∈ Finset.range N, (k : ℝ)) / (N : ℝ) ≤ (N : ℝ) / 2 := by
  have h : (∑ k ∈ Finset.range N, (k : ℝ)) ≤ (N : ℝ) / 2 * (N : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      nlinarith only [ih]
  by_cases hN : N = 0
  · simp [hN]
  · exact (div_le_iff₀ (by positivity : 0 < (N : ℝ))).mpr h

theorem principal_riesz_bound (N : ℕ) :
    riesz primeWeight N - (N : ℝ) / 2 ≤ prefixAverage residual N := by
  have hs : (∑ k ∈ Finset.range N,
      ((∑ n ∈ Finset.range (k + 1), primeWeight n) - (k : ℝ))) ≤
      prefixReal residual N := by
    unfold prefixReal
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = 0
    · subst k
      simpa [residual, partial_zero] using theta_sum_bound 0
    · rw [if_neg hk]
      exact theta_sum_bound k
  rw [Finset.sum_sub_distrib] at hs
  have hd := div_le_div_of_nonneg_right hs (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  rw [sub_div, prefix_eq_riesz] at hd
  exact (sub_le_sub_left (mean_index_le N) (riesz primeWeight N)).trans hd

/-- The order exponent is chosen after the prospective zero. -/
def FourthPrimeAt (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    ((m^4 : ℕ) : ℝ) / 2 - C * ((m^4 : ℕ) : ℝ)^a ≤ riesz primeWeight (m^4)

theorem principal_fourth_mean {a : ℝ} (ha : 1/2 < a) (h : FourthPrimeAt a) :
    MeanLower principalPolar.error a := by
  rw [polar_error]
  obtain ⟨C, hC, hlow⟩ := SplitPNT.interpolate ha weight_upper h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hlow] with N hN
  refine le_trans ?_ (principal_riesz_bound N)
  linarith only [hN]

theorem xi_nonzero {a : ℝ} (ha : 1/2 < a) (ha1 : a < 1)
    (h : FourthPrimeAt a) {s : ℂ} (hs : a < s.re) :
    entireRiemannXi s ≠ 0 :=
  SplitPNT.polar_nonzero principalPolar ha.le ha1 (principal_fourth_mean ha h) hs

theorem rh_of_fourth_means (h : ∀ a : ℝ, 1/2 < a → a < 1 → FourthPrimeAt a) :
    _root_.RiemannHypothesis := by
  have right (s : ℂ) (hs : 1/2 < s.re) : entireRiemannXi s ≠ 0 := by
    let a : ℝ := (1/2 + min s.re 1) / 2
    have hg : (1:ℝ)/2 < min s.re 1 := lt_min hs (by norm_num)
    have ha : 1/2 < a := by unfold a; linarith
    have ha1 : a < 1 := by unfold a; linarith only [min_le_right s.re (1:ℝ)]
    have has : a < s.re := by unfold a; linarith only [hs, min_le_left s.re (1:ℝ)]
    exact xi_nonzero ha ha1 (h a ha ha1) has
  apply riemannHypothesis_iff_entireRiemannXi_zeros_on_critical_line.mpr
  intro s hz
  apply le_antisymm
  · exact le_of_not_gt fun hs => right s hs hz
  · apply le_of_not_gt
    intro hs
    have hr : 1/2 < (1-s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    apply right (1-s) hr
    rw [entireRiemannXi_one_sub, hz]

end Secondgen.Admission.OddURH.PrincipalFourth

end
