import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandGerm

/-!
# Local Euler products supply the germ estimate

Use the logarithm anchored at s = 3. Only the limit of finite logarithms
on a fixed neighborhood and absolute summability with the half-unit
margin enter. The norm estimate for their tails is uniform on a smaller
disk. The exponential comparison uses the completion itself as the
bounded factor, avoiding a choice of logarithm for the completion.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter Metric
open scoped Topology

namespace EulerData

def logTerm (E : EulerData) (w : ℂ) (n : ℕ) : ℂ :=
  E.logCoeff n / (n : ℂ)^3 * (Complex.exp (-w * (Real.log (n : ℝ) : ℂ)) - 1)

def logBlock (E : EulerData) (w : ℂ) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 X, E.logTerm w n

/-- For n at least two this is |ℓ_n| n^(-5/2). -/
def weight (E : EulerData) (n : ℕ) : ℝ :=
  ‖E.logCoeff n‖ / (n : ℝ)^3 * Real.exp (Real.log (n : ℝ) / 2)

def weightSum (E : EulerData) : ℝ := ∑' n, E.weight n

theorem weight_nonneg (E : EulerData) (n : ℕ) : 0 ≤ E.weight n := by
  unfold weight
  positivity

theorem weightSum_nonneg (E : EulerData) : 0 ≤ E.weightSum := tsum_nonneg E.weight_nonneg

theorem term_le (E : EulerData) {X n : ℕ} (hX : 1 ≤ X) (hn : X < n)
    {w : ℂ} (hw : ‖w‖ ≤ 1/4) :
    ‖E.logTerm w n‖ ≤ E.weight n * (2 * Real.exp (-(Real.log (X : ℝ)) / 4)) := by
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hxn : (X : ℝ) ≤ n := by exact_mod_cast hn.le
  have hl := Real.log_le_log (zero_lt_one.trans_le hx) hxn
  have hp := Real.log_nonneg (hx.trans hxn)
  have he : (-w * (Real.log (n : ℝ) : ℂ)).re ≤ Real.log (n : ℝ) / 4 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hp]
    linarith [mul_le_mul_of_nonneg_right hw hp]
  have hb : ‖Complex.exp (-w * (Real.log (n : ℝ) : ℂ)) - 1‖ ≤
      Real.exp (Real.log (n : ℝ) / 2) * (2 * Real.exp (-(Real.log (X : ℝ)) / 4)) := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, norm_one, mul_left_comm, ← Real.exp_add, two_mul]
    exact add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.one_le_exp (by linarith))
  rw [logTerm, norm_mul, norm_div, norm_pow, Complex.norm_natCast, weight, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem block_tail (E : EulerData) (hs : Summable E.weight)
    {w t : ℂ} (hw : ‖w‖ ≤ 1/4) (ht : Tendsto (E.logBlock w) atTop (𝓝 t))
    {X : ℕ} (hX : 1 ≤ X) :
    ‖E.logBlock w X - t‖ ≤ E.weightSum * (2 * Real.exp (-(Real.log (X : ℝ)) / 4)) := by
  rw [norm_sub_rev]
  apply le_of_tendsto (ht.sub_const (E.logBlock w X)).norm
  filter_upwards [eventually_ge_atTop X] with Y hY
  change ‖E.logBlock w Y - E.logBlock w X‖ ≤ _
  rw [logBlock, logBlock, ← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right hY)]
  let s := Finset.Icc 2 Y \ Finset.Icc 2 X
  have hpiece (n : ℕ) (hn : n ∈ s) :
      ‖E.logTerm w n‖ ≤ E.weight n * (2 * Real.exp (-(Real.log (X : ℝ)) / 4)) := by
    obtain ⟨hl, hr⟩ := Finset.mem_sdiff.mp hn
    have hnX : X < n := lt_of_not_ge (fun h => hr (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hl).1, h⟩))
    exact E.term_le hX hnX hw
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpiece).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum s (fun n _ => E.weight_nonneg n))
    (by positivity)

theorem germ_error (E : EulerData) {Z : ℂ → Prop} {D : Completion Z} {w t : ℂ}
    (he : D.shifted w = E.factor (3 + w) / E.factor 3 * Complex.exp t) (X : ℕ) :
    E.germ X w - D.shifted w =
      D.shifted w * (Complex.exp (E.logBlock w X - t) - 1) := by
  change E.factor (3 + w) / E.factor 3 * Complex.exp (E.logBlock w X) - D.shifted w = _
  rw [he, mul_sub, mul_one, mul_assoc, ← Complex.exp_add, add_sub_cancel]

end EulerData

variable {Z : ℂ → Prop}

/-- The local normalized Euler identity, with ordinary partial sums and
no prescribed convergence rate. -/
def LocalEuler (D : Completion Z) (E : EulerData) : Prop :=
  Summable E.weight ∧ ∃ r : ℝ, 0 < r ∧ ∀ w : ℂ, ‖w‖ ≤ r → ∃ t : ℂ,
    Tendsto (E.logBlock w) atTop (𝓝 t) ∧
    D.shifted w = E.factor (3 + w) / E.factor 3 * Complex.exp t

theorem LocalEuler.germBound {D : Completion Z} {E : EulerData}
    (h : LocalEuler D E) : GermBound D E := by
  obtain ⟨hs, r, hr, hid⟩ := h
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    D.shifted_diff.continuous.continuousOn
  have hw := E.weightSum_nonneg
  have hc : Tendsto (fun X : ℕ => Real.log (X : ℝ) / 4) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have ht : Tendsto (fun X : ℕ => E.weightSum * (2 * Real.exp (-(Real.log (X : ℝ)) / 4)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div, mul_zero] using
      (((Real.tendsto_exp_neg_atTop_nhds_zero.comp hc).const_mul 2).const_mul E.weightSum)
  refine ⟨min r (1/4), 4 * max 0 B * E.weightSum, lt_min hr (by norm_num), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds one_pos)] with X hX he
  intro w hwr
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hwr
  obtain ⟨t, hlim, heq⟩ := hid w h₁
  have hb : ‖D.shifted w‖ ≤ max 0 B :=
    (hB w (by simpa [mem_closedBall, dist_zero_right] using h₁)).trans (le_max_right _ _)
  have hh := E.block_tail hs h₂ hlim hX
  have hsmall : ‖E.logBlock w X - t‖ ≤ 1 := hh.trans (le_of_lt he)
  rw [E.germ_error heq X, norm_mul]
  refine (mul_le_mul hb ((Complex.norm_exp_sub_one_le hsmall).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))) (norm_nonneg _) (le_max_left _ _)).trans_eq ?_
  ring

end Secondgen.Admission.OddURH.GrandReadout

end
