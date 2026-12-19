import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandTaylor
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# From a local Euler error to expanding Taylor disks

The arithmetic input is a bound by C X^(-1/4) on a single fixed disk at
the normalization point. Cauchy's estimate applies to the difference of
the two germs on that disk. At the prescribed degree the cost of evaluating
the coefficient errors on the expanding disk is absorbed by the prime
cutoff. No convergence of the Euler logarithm left of its germ is required.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter Metric
open scoped Topology

variable {Z : ℂ → Prop}

/-- Only values near zero in the local w-coordinate are compared. -/
def GermBound (D : Completion Z) (E : EulerData) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ᶠ X in atTop, ∀ w : ℂ, ‖w‖ ≤ r →
    ‖E.germ X w - D.shifted w‖ ≤ C * Real.exp (-(Real.log (X : ℝ)) / 4)

theorem EulerData.common_disk (E : EulerData) :
    ∃ r : ℝ, 0 < r ∧ ∀ X, DifferentiableOn ℂ (E.germ X) (ball 0 r) := by
  have hc : Tendsto (fun w : ℂ => 3 + w) (𝓝 0) (𝓝 3) := by
    simpa only [id_eq, add_zero] using (continuous_const.add continuous_id :
      Continuous (fun w : ℂ => 3 + w)).tendsto 0
  have hd : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ E.factor (3 + w) :=
    hc.eventually (Complex.analyticAt_iff_eventually_differentiableAt.mp E.analytic)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hd
  refine ⟨r, hr, fun X w hw => ?_⟩
  have hf : DifferentiableAt ℂ E.factor (3 + w) := hball hw
  have hcomp : DifferentiableAt ℂ (fun u => E.factor (3 + u)) w :=
    hf.comp w (show DifferentiableAt ℂ (fun u : ℂ => 3 + u) w by fun_prop)
  apply DifferentiableAt.differentiableWithinAt
  unfold EulerData.germ
  have hexp : DifferentiableAt ℂ (fun u : ℂ => Complex.exp
      (∑ n ∈ Finset.Icc 2 X, E.logCoeff n / (n : ℂ)^3 *
        (Complex.exp (-u * (Real.log (n : ℝ) : ℂ)) - 1))) w := by fun_prop
  exact (hcomp.div_const (E.factor 3)).mul hexp

namespace GermBound

theorem square_le_log (X : ℕ) (hX : 1 ≤ X) : (scale X)^2 ≤ Real.log (X : ℝ) := by
  have hx : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have he : scale X ≤ Real.sqrt (Real.log (X : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ (scale_nonneg X) he 2).trans_eq (Real.sq_sqrt hx)

/-- Exponential growth in the degree eventually dominates the linear
increase of the evaluation radius, even for arbitrarily small fixed r. -/
private theorem radius_cost {r : ℝ} (hr : 0 < r) :
    ∀ᶠ X in atTop, outerRadius X / r ≤ Real.exp (scale X / 4) / 2 := by
  have ht := (Real.tendsto_exp_div_pow_atTop 1).comp
    (scale_grows.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  filter_upwards [ht.eventually (eventually_ge_atTop (32/r)),
    scale_grows.eventually (eventually_ge_atTop (5/2))] with X he hx
  change 32 / r ≤ Real.exp (scale X / 4) / (scale X / 4)^1 at he
  rw [pow_one, le_div_iff₀ (by linarith : 0 < scale X / 4)] at he
  have hb : 2 * (outerRadius X / r) ≤ 32 / r * (scale X / 4) := by
    unfold outerRadius
    field_simp
    linarith
  linarith

theorem coefficient_cost {r : ℝ} (hr : 0 < r) :
    ∀ᶠ X in atTop, Real.exp (-(Real.log (X : ℝ)) / 4) *
      (outerRadius X / r)^degree X ≤ (1/2 : ℝ)^degree X := by
  filter_upwards [radius_cost hr, eventually_ge_atTop 1] with X hx hX
  have h0 : 0 ≤ outerRadius X / r := by
    have := scale_nonneg X
    unfold outerRadius
    positivity
  have he : -(Real.log (X : ℝ)) / 4 + (degree X : ℝ) * (scale X / 4) ≤ 0 := by
    change -(Real.log (X : ℝ)) / 4 + scale X * (scale X / 4) ≤ 0
    nlinarith [square_le_log X hX]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hx (degree X))
    (Real.exp_pos _).le).trans ?_
  rw [div_pow, ← Real.exp_nat_mul, ← mul_div_assoc, ← Real.exp_add, div_pow, one_pow]
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr he) (by positivity)

private theorem error_limit (C : ℝ) :
    Tendsto (fun X => (scale X + 1) * (C * (1/2 : ℝ)^degree X)) atTop (𝓝 0) := by
  have h₁ := tendsto_self_mul_const_pow_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have h := ((h₁.add h₂).const_mul C).comp degree_grows
  rw [zero_add, mul_zero] at h
  refine h.congr' (Eventually.of_forall (fun X => ?_))
  change C * ((degree X : ℝ) * (1/2)^degree X + (1/2)^degree X) =
    (scale X + 1) * (C * (1/2)^degree X)
  unfold scale
  ring

variable {D : Completion Z} {E : EulerData}

/-- Keep the coefficient error separate from the Taylor tail of H. -/
theorem estimate (h : GermBound D E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X in atTop, ∀ z : ℂ, ‖z - 5/2‖ ≤ outerRadius X →
      ‖(E.poly X).eval z - Taylor.truncation D.shifted (degree X) z‖ ≤
        (scale X + 1) * (C * (1/2)^degree X) := by
  obtain ⟨s, C, hs, hC, hc⟩ := h
  obtain ⟨a, ha, hd⟩ := E.common_disk
  let r := min 1 (min s (a/2))
  have hr : 0 < r := lt_min one_pos (lt_min hs (half_pos ha))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrs : r ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hra : r < a := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self ha)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, coefficient_cost hr] with X hX hcost
  have hf : DiffContOnCl ℂ (E.germ X) (ball 0 r) :=
    ((hd X).mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball hra))).diffContOnCl
  have h0 : AnalyticAt ℂ (E.germ X) 0 :=
    (hd X).analyticAt (ball_mem_nhds _ ha)
  have hb : ∀ w ∈ sphere (0 : ℂ) r,
      ‖(E.germ X - D.shifted) w‖ ≤ C * Real.exp (-(Real.log (X : ℝ)) / 4) := by
    intro w hw
    have hw' : ‖w‖ = r := by simpa using mem_sphere_iff_norm.mp hw
    exact hX w (hw'.le.trans hrs)
  intro z hz
  rw [Taylor.poly_eval, Taylor.truncation, Taylor.truncation, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hpiece (k : ℕ) (hk : k ∈ Finset.range (degree X + 1)) :
      ‖Taylor.term (E.germ X) k z - Taylor.term D.shifted k z‖ ≤ C * (1/2)^degree X := by
    rw [← Taylor.term_sub h0 (D.shifted_diff.analyticAt 0)]
    have hl := Taylor.term_bound hr (hf.sub D.shifted_diff.diffContOnCl) hb k z
    have h1 : 1 ≤ outerRadius X / r := by
      rw [le_div_iff₀ hr]
      unfold outerRadius
      linarith [scale_nonneg X]
    have hp : (‖z - 5/2‖ / r)^k ≤ (outerRadius X / r)^degree X :=
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz hr.le) k).trans
        (pow_le_pow_right₀ h1 (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    refine hl.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcost hC
  refine (Finset.sum_le_sum hpiece).trans ?_
  simp [Finset.sum_const, nsmul_eq_mul, scale]

theorem approximation (h : GermBound D E) : Approximation D E := by
  obtain ⟨C, _, hc⟩ := h.estimate
  intro ε hε
  filter_upwards [hc, (error_limit C).eventually (gt_mem_nhds hε)] with X he ht
  exact fun z hz => (he z hz).trans (le_of_lt ht)

theorem anchors (h : GermBound D E) : AnchorLimits D E := h.approximation.anchors

theorem smallTail (h : GermBound D E) (growth : D.Growth) (W : ∀ N, RootWindow D E N) :
    SmallTail W := (h.approximation.circles growth).dyadic.smallTail W

end GermBound

end Secondgen.Admission.OddURH.GrandReadout

end
