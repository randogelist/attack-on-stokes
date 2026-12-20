import RHRedWeakPNT.Spine.Abel

/-!
For a nonprincipal character, Abel summation gives a holomorphic series
throughout Re(s) > 1/2. Bound the finite difference by the derivative
along a real segment, and use uniform convergence on a bounded convex
domain containing both the evaluation point and 2.
-/

noncomputable section
namespace RHRedWeakPNT

open Filter Set DirichletCharacter
open scoped Topology

private theorem invTerm_difference (n : ℕ) (s : ℂ) (hs : 1 / 2 < s.re) :
    ‖invTerm n s - invTerm (n + 1) s‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  let a := (n : ℝ) + 1
  have ha : 1 ≤ a := by
    unfold a
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hs0 : s ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    norm_num at hs
  let f (t : ℝ) := (t : ℂ) ^ (-s)
  let g (t : ℝ) := -s * (t : ℂ) ^ (-s - 1)
  have hd : ∀ t ∈ Icc a (a + 1), HasDerivWithinAt f (g t) (Icc a (a + 1)) t := by
    intro t ht
    exact (hasDerivAt_ofReal_cpow_const (ha0.trans_le ht.1).ne'
      (neg_ne_zero.mpr hs0)).hasDerivWithinAt
  have hb : ∀ t ∈ Ico a (a + 1), ‖g t‖ ≤ ‖s‖ * a ^ (-(3 / 2 : ℝ)) := by
    intro t ht
    unfold g
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (ha0.trans_le ht.1),
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (ha.trans ht.1) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos ha0 ht.1 (by norm_num)
  have hdif := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (a + 1)
    (right_mem_Icc.mpr (by linarith))
  rw [add_sub_cancel_left, mul_one, ← norm_neg (f (a + 1) - f a), neg_sub] at hdif
  simpa only [f, a, invTerm, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Nat.cast_add, Nat.cast_one] using hdif

theorem abelTerm_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (n : ℕ) (s : ℂ) (hs : 1 / 2 < s.re) :
    ‖abelTerm χ n s‖ ≤ (q : ℝ) * ‖s‖ * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  rw [abelTerm, norm_mul, mul_assoc]
  exact mul_le_mul (pref_le χ hχ (n + 1)) (invTerm_difference n s hs)
    (norm_nonneg _) (Nat.cast_nonneg _)

theorem abel_majorant_summable (C : ℝ) :
    Summable (fun n : ℕ => C * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have ht := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) 1).mpr hp
  simpa only [Nat.cast_add, Nat.cast_one] using ht.mul_left C

private theorem abel_differentiable {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    Differentiable ℂ (abelTerm χ n) := by
  have hd (m : ℕ) : Differentiable ℂ (invTerm m) := by
    have hm : (m : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show m + 1 ≠ 0 by omega)
    exact (differentiable_id.neg : Differentiable ℂ (fun s : ℂ => -s)).const_cpow
      (Or.inl hm)
  exact ((hd n).sub (hd (n + 1))).const_mul (pref χ (n + 1))

theorem abel_continuation {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) (hs : 1 / 2 < s.re) :
    HasSum (fun n => abelTerm χ n s) (χ.LFunction s) := by
  let R : ℝ := ‖s‖ + ‖(2 : ℂ)‖ + 1
  let U : Set ℂ := {z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 R
  let F (z : ℂ) := ∑' n, abelTerm χ n z
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hconn : IsPreconnected U :=
    ((convex_halfSpace_re_gt (1 / 2)).inter (convex_ball (0 : ℂ) R)).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by
    refine ⟨by change (1 / 2 : ℝ) < (2 : ℂ).re; norm_num, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    unfold R
    linarith [norm_nonneg s]
  have hsin : s ∈ U := by
    refine ⟨hs, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    unfold R
    linarith [norm_nonneg (2 : ℂ)]
  have hb (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖abelTerm χ n z‖ ≤ (q : ℝ) * R * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    have hR : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz.2
    exact (abelTerm_bound χ hχ n z hz.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR.le (Nat.cast_nonneg _))
        (Real.rpow_nonneg (by positivity) _))
  have hsumm (z : ℂ) (hz : z ∈ U) : Summable (fun n => abelTerm χ n z) :=
    Summable.of_norm_bounded (abel_majorant_summable ((q : ℝ) * R)) (fun n => hb n z hz)
  have hd : DifferentiableOn ℂ F U :=
    Complex.differentiableOn_tsum_of_summable_norm (F := abelTerm χ)
      (abel_majorant_summable ((q : ℝ) * R))
      (fun n => (abel_differentiable χ n).differentiableOn) hU hb
  have he : F =ᶠ[𝓝 (2 : ℂ)] χ.LFunction := by
    have hright : IsOpen {z : ℂ | 1 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hU.mem_nhds h2, hright.mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} from by change (1 : ℝ) < (2 : ℂ).re; norm_num)]
      with z hz hz'
    exact tendsto_nhds_unique (hsumm z hz).hasSum.tendsto_sum_nat (abel_hasSum χ hχ z hz')
  have heq : F s = χ.LFunction s :=
    (hd.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      ((differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU)
      hconn h2 he hsin
  rw [← heq]
  exact (hsumm s hsin).hasSum

end RHRedWeakPNT
