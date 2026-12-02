/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import Mathlib.Analysis.Analytic.Order
import RiemannHypothesis.GammaCancellation.PoleSet
import RiemannHypothesis.Xi.ZetaZeroBridge
import RiemannHypothesis.Xi.SignTargets

namespace OverflowResidueRH

/-- A nontrivial zeta zero is not a pullback of a Gamma pole. -/
theorem half_not_mem_gammaPoleSet_of_nontrivial_zeta_zero
    {s : ℂ} (hzeta : riemannZeta s = 0)
    (hnot_trivial : ¬ ∃ n : ℕ, s = -2 * (n + 1)) :
    s / 2 ∉ gammaPoleSet := by
  rintro ⟨n, hn⟩
  by_cases hn0 : n = 0
  · subst n
    have hs0 : s = 0 := by
      linear_combination 2 * hn
    subst s
    norm_num [riemannZeta_zero] at hzeta
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    apply hnot_trivial
    refine ⟨m, ?_⟩
    have hn' : s / 2 = -((m : ℂ) + 1) := by
      simpa using hn
    linear_combination 2 * hn'

/-- A zero of the entire xi function cannot occur at a pullback of a Gamma
pole.  Negative even points are moved by the functional equation to
`re s > 1`; the remaining pole-pullback point is `s = 0`, where xi is
`1 / 2`. -/
theorem half_not_mem_gammaPoleSet_of_entireRiemannXi_zero
    {s : ℂ} (hxi : entireRiemannXi s = 0) :
    s / 2 ∉ gammaPoleSet := by
  have hs := (entireRiemannXi_zero_re_mem_Ioo hxi).1
  exact mt half_mem_gammaPoleSet_iff.mp
    (mt Complex.Gammaℝ_eq_zero_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos hs))

open Complex Filter Topology

/-- Consequently, the imaginary coordinate of every centered-pullback zero
lies strictly between `-1/2` and `1/2`.  This is the geometric input that
compares pullback norm shells with zeta-height slabs. -/
theorem entireXiPullback_zero_im_abs_lt_half
    {z : ℂ} (hz : EntireXiPullback z = 0) :
    |z.im| < (1 / 2 : ℝ) := by
  have hstrip := entireRiemannXi_zero_re_mem_Ioo
    (s := (1 / 2 : ℂ) + Complex.I * z) hz
  rw [critical_shift_re] at hstrip
  rw [abs_lt]
  constructor <;> linarith [hstrip.1, hstrip.2]

/-! ### Exact analytic multiplicity across the xi--zeta bridge -/

/-- The local analytic unit relating `entireRiemannXi` to `riemannZeta`
inside the critical strip. -/
private noncomputable def entireRiemannXiZetaUnit (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * Complex.Gammaℝ s

/-- Deligne's real Gamma factor is analytic wherever its argument has
positive real part.  We obtain this without a separate pole-set calculation:
its reciprocal is entire, and is nonzero on this half-plane. -/
private theorem analyticAt_GammaReal_of_re_pos
    {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ Complex.Gammaℝ s := by
  have hinv : AnalyticAt ℂ (fun w : ℂ => (Complex.Gammaℝ w)⁻¹) s :=
    Complex.differentiable_Gammaℝ_inv.analyticAt s
  have hinv_ne : (Complex.Gammaℝ s)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs)
  have hdouble := hinv.inv hinv_ne
  change AnalyticAt ℂ (fun w : ℂ => ((Complex.Gammaℝ w)⁻¹)⁻¹) s at hdouble
  simpa only [inv_inv] using hdouble

private theorem analyticAt_entireRiemannXiZetaUnit_of_re_pos
    {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ entireRiemannXiZetaUnit s := by
  have hpoly :
      AnalyticAt ℂ (fun w : ℂ => (1 / 2 : ℂ) * w * (w - 1)) s := by
    fun_prop
  exact hpoly.mul (analyticAt_GammaReal_of_re_pos hs)

/-- At a zero of `entireRiemannXi`, the entire xi function agrees in a full
neighborhood with a nonvanishing analytic unit times `riemannZeta`. -/
private theorem
    entireRiemannXi_eventuallyEq_zetaUnit_mul_riemannZeta_at_zero
    {s : ℂ} (hxi : entireRiemannXi s = 0) :
    entireRiemannXi =ᶠ[𝓝 s] entireRiemannXiZetaUnit * riemannZeta := by
  have hstrip := entireRiemannXi_zero_re_mem_Ioo hxi
  have hs0 : s ≠ 0 := by
    intro hs
    subst s
    norm_num at hstrip
  have hs1 : s ≠ 1 := by
    intro hs
    subst s
    norm_num at hstrip
  have hpos : ∀ᶠ w : ℂ in 𝓝 s, 0 < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hstrip.1
  filter_upwards [hpos, eventually_ne_nhds hs0, eventually_ne_nhds hs1]
    with w hwpos hw0 hw1
  change entireRiemannXi w =
    entireRiemannXiZetaUnit w * riemannZeta w
  rw [entireRiemannXi_eq_completedRiemannZeta hw0 hw1,
    completedRiemannZeta_eq_GammaReal_mul_riemannZeta hw0
      (Complex.Gammaℝ_ne_zero_of_re_pos hwpos)]
  unfold entireRiemannXiZetaUnit
  ring

/-- At every zero of `entireRiemannXi`, its analytic order is exactly the
analytic order of `riemannZeta`.  Thus the xi--zeta zero correspondence
preserves multiplicity, rather than merely preserving the zero set. -/
theorem entireRiemannXi_analyticOrderAt_eq_riemannZeta_of_zero
    {s : ℂ} (hxi : entireRiemannXi s = 0) :
    analyticOrderAt entireRiemannXi s =
      analyticOrderAt riemannZeta s := by
  have hstrip := entireRiemannXi_zero_re_mem_Ioo hxi
  have hs1 : s ≠ 1 := by
    intro hs
    subst s
    norm_num at hstrip
  have hunit : AnalyticAt ℂ entireRiemannXiZetaUnit s :=
    analyticAt_entireRiemannXiZetaUnit_of_re_pos hstrip.1
  have hunit_ne : entireRiemannXiZetaUnit s ≠ 0 := by
    unfold entireRiemannXiZetaUnit
    have hs0 : s ≠ 0 := by
      intro hs
      subst s
      norm_num at hstrip
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (by norm_num) hs0)
        (sub_ne_zero.mpr hs1))
      (Complex.Gammaℝ_ne_zero_of_re_pos hstrip.1)
  have hzeta : AnalyticAt ℂ riemannZeta s := by
    exact analyticOn_riemannZeta s (by simpa using hs1)
  rw [analyticOrderAt_congr
    (entireRiemannXi_eventuallyEq_zetaUnit_mul_riemannZeta_at_zero hxi)]
  rw [analyticOrderAt_mul hunit hzeta,
    hunit.analyticOrderAt_eq_zero.mpr hunit_ne, zero_add]

/-- Natural-number form of exact xi--zeta multiplicity preservation. -/
theorem entireRiemannXi_analyticOrderNatAt_eq_riemannZeta_of_zero
    {s : ℂ} (hxi : entireRiemannXi s = 0) :
    analyticOrderNatAt entireRiemannXi s =
      analyticOrderNatAt riemannZeta s :=
  congrArg ENat.toNat
    (entireRiemannXi_analyticOrderAt_eq_riemannZeta_of_zero hxi)

/-- Exact analytic multiplicity preservation, stated directly for Mathlib's
predicate of a nontrivial zeta zero. -/
theorem entireRiemannXi_analyticOrderAt_eq_riemannZeta_of_mathlib_nontrivial_zero
    {s : ℂ} (hs : IsMathlibNontrivialZetaZero s) :
    analyticOrderAt entireRiemannXi s =
      analyticOrderAt riemannZeta s :=
  entireRiemannXi_analyticOrderAt_eq_riemannZeta_of_zero
    (entireRiemannXi_eq_zero_iff_mathlib_nontrivial_zeta_zero.mpr hs)

/-- Natural-number multiplicity preservation, stated directly for Mathlib's
predicate of a nontrivial zeta zero. -/
theorem entireRiemannXi_analyticOrderNatAt_eq_riemannZeta_of_mathlib_nontrivial_zero
    {s : ℂ} (hs : IsMathlibNontrivialZetaZero s) :
    analyticOrderNatAt entireRiemannXi s =
      analyticOrderNatAt riemannZeta s :=
  entireRiemannXi_analyticOrderNatAt_eq_riemannZeta_of_zero
    (entireRiemannXi_eq_zero_iff_mathlib_nontrivial_zeta_zero.mpr hs)

/-- The repository's remaining left-half-plane logarithmic-derivative sign
condition implies Mathlib's literal `RiemannHypothesis`.  All regularity,
Schwarz-reflection, nontriviality, exceptional-point, and zero-correspondence
obligations have been discharged; `h_sign` is the only hypothesis. -/
theorem riemannHypothesis_of_entireXi_leftHalfPlaneLogDerivSign
    (h_sign : EntireXi.leftHalfPlaneLogDerivSign) :
    RiemannHypothesis :=
  riemannHypothesis_iff_entireXiPullback_zeros_real.mpr
    (EntireXiPullback.zeros_real_of_sign h_sign)

end OverflowResidueRH
