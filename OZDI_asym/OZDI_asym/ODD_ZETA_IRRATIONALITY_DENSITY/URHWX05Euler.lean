import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Jets
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# WX-05. A uniform estimate for the Euler germ at s = 3

Use absolute convergence at s = 2 only. The finite exponent through X
is compared with the supplied logarithm on one small disk. The factor
bounding the exponential error is the pole-cleared function itself.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter Metric TheEndOfRH
open scoped Topology

theorem halfPlane_ne {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hw
  exact lt_irrefl _ hw

theorem halfPlane_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (halfPlaneCoord w).re := by
  have hh : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  rw [Complex.sq_norm, Complex.normSq_apply] at hh
  rw [halfPlaneCoord, Complex.div_re, ← add_div]
  refine div_pos ?_ (Complex.normSq_pos.mpr (halfPlane_ne hw))
  norm_num [Complex.mul_re, Complex.mul_im]
  linarith

theorem halfPlane_diff {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableAt ℂ halfPlaneCoord w := by
  unfold halfPlaneCoord
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (halfPlane_ne hw)

theorem disk_ne {s : ℂ} (hs : 0 < s.re) : s + 3 ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  norm_num at he
  linarith

theorem disk_lt {s : ℂ} (hs : 0 < s.re) : ‖diskCoord s‖ < 1 := by
  have h : ‖s - 3‖ ^ 2 < ‖s + 3‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    norm_num [Complex.normSq_apply]
    linarith
  rw [diskCoord, norm_div, div_lt_one₀ (norm_pos_iff.mpr (disk_ne hs))]
  nlinarith [norm_nonneg (s - 3), norm_nonneg (s + 3)]

theorem disk_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ diskCoord s := by
  unfold diskCoord
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (disk_ne hs)

theorem halfPlane_disk {s : ℂ} (hs : 0 < s.re) : halfPlaneCoord (diskCoord s) = s := by
  rw [halfPlaneCoord, div_eq_iff (halfPlane_ne (disk_lt hs)), diskCoord]
  have hn := disk_ne hs
  field_simp
  ring

def cutoffDecay (X : ℕ) : ℝ := Real.exp (-(Real.log (X : ℝ)) / 2)

theorem decay_pos (X : ℕ) : 0 < cutoffDecay X := Real.exp_pos _

theorem decay_tendsto : Tendsto cutoffDecay atTop (𝓝 0) := by
  have h : Tendsto (fun X : ℕ => Real.log (X : ℝ) / 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  unfold cutoffDecay
  simpa only [Function.comp_def, neg_div] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h

namespace PrimeData

variable (D : PrimeData)

theorem germ_diff (X : ℕ) : DifferentiableOn ℂ (D.germ X) (ball 0 1) := by
  intro w hw
  have h := halfPlane_diff (w := w) (by simpa only [mem_ball, dist_zero_right] using hw)
  have hl (q : ℕ) : DifferentiableAt ℂ (fun u => D.logTerm q (halfPlaneCoord u)) w := by
    by_cases hq : IsPrimePow q
    · have hne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
      simp only [logTerm, if_pos hq]
      exact ((h.neg).const_cpow (Or.inl hne)).const_mul _
    · simp only [logTerm, if_neg hq]
      exact differentiableAt_const _
  have he : DifferentiableAt ℂ
      (fun u => ∑ q ∈ Finset.range (X + 1), D.logTerm q (halfPlaneCoord u)) w :=
    DifferentiableAt.fun_sum fun q _ => hl q
  exact ((D.pole.differentiableAt.comp w h).mul he.cexp).differentiableWithinAt

theorem approx_diff (X : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (D.approx X) s := by
  unfold approx
  exact DifferentiableAt.fun_sum fun k _ => ((disk_diff hs).pow k).const_mul _

def mass (q : ℕ) : ℝ := ‖D.logTerm q 2‖

theorem log_norm {q : ℕ} (hq : IsPrimePow q) (s : ℂ) :
    ‖D.logTerm q s‖ = ‖D.coeff q‖ * Real.exp (Real.log (q : ℝ) * -s.re) := by
  have hp : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero hq.ne_zero)
  rw [logTerm, if_pos hq, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re, Real.rpow_def_of_pos hp]

theorem tail_term {X q : ℕ} (hx : 1 ≤ X) (hq : X < q) {s : ℂ} (hs : 5/2 ≤ s.re) :
    ‖D.logTerm q s‖ ≤ D.mass q * cutoffDecay X := by
  by_cases hp : IsPrimePow q
  · have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
    have hq' : (X : ℝ) ≤ q := by exact_mod_cast hq.le
    have hl := Real.log_le_log (zero_lt_one.trans_le hx') hq'
    have hpos := Real.log_nonneg (hx'.trans hq')
    rw [mass, D.log_norm hp, D.log_norm hp, cutoffDecay, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hs hpos]
  · simp [mass, logTerm, hp]

theorem tail_sum (hm : Summable D.mass) {X : ℕ} (hx : 1 ≤ X)
    {s z : ℂ} (hs : 5/2 ≤ s.re) (hz : HasSum (fun q => D.logTerm q s) z) :
    ‖(∑ q ∈ Finset.range (X + 1), D.logTerm q s) - z‖ ≤
      (∑' q, D.mass q) * cutoffDecay X := by
  rw [norm_sub_rev]
  apply le_of_tendsto (hz.tendsto_sum_nat.sub_const
    (∑ q ∈ Finset.range (X + 1), D.logTerm q s)).norm
  filter_upwards [eventually_ge_atTop (X+1)] with Y hy
  rw [← Finset.sum_sdiff_eq_sub (Finset.range_mono hy)]
  let S := Finset.range Y \ Finset.range (X+1)
  have ht (q : ℕ) (hq : q ∈ S) : ‖D.logTerm q s‖ ≤ D.mass q * cutoffDecay X := by
    have hn := (Finset.mem_sdiff.mp hq).2
    have hq' : X + 1 ≤ q := le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
    exact D.tail_term hx hq' hs
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ht).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hm.sum_le_tsum S (fun _ _ => norm_nonneg _))
    (decay_pos X).le

end PrimeData

namespace EulerMatch

variable {H : StripLFamily} {m : H.Object} (A : EulerMatch H m)

def diskValue (w : ℂ) : ℂ := A.U (halfPlaneCoord w)

theorem diskValue_diff : DifferentiableOn ℂ A.diskValue (ball 0 1) := by
  intro w hw
  have h : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
  exact ((A.analytic _ (halfPlane_pos h)).differentiableAt.comp w
    (halfPlane_diff h)).differentiableWithinAt

theorem mass_summable : Summable A.data.mass := by
  obtain ⟨z, hz, _⟩ := A.euler 2 (by norm_num)
  exact hz.summable.norm

theorem germ_bound :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧ ∀ᶠ X in atTop, ∀ w : ℂ, ‖w‖ ≤ r →
      ‖A.data.germ X w - A.diskValue w‖ ≤ C * cutoffDecay X := by
  have hh : ContinuousAt (fun w => (halfPlaneCoord w).re) 0 :=
    Complex.continuous_re.continuousAt.comp (halfPlane_diff (w := 0) (by simp)).continuousAt
  have hg : ∀ᶠ w : ℂ in 𝓝 0, 5/2 < (halfPlaneCoord w).re :=
    hh.tendsto.eventually (lt_mem_nhds (by norm_num [halfPlaneCoord]))
  obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp hg
  let r := min (1/2 : ℝ) (b/2)
  have hr : 0 < r := lt_min (by norm_num) (half_pos hb)
  have h1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hb' : r < b := (min_le_right _ _).trans_lt (half_lt_self hb)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (A.diskValue_diff.continuousOn.mono (closedBall_subset_ball h1))
  let M := ∑' q, A.data.mass q
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  have ht : Tendsto (fun X => M * cutoffDecay X) atTop (𝓝 0) := by
    simpa only [mul_zero] using decay_tendsto.const_mul M
  refine ⟨r, max 0 B * (2*M), hr, h1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds one_pos)] with X hx hsmall
  intro w hw
  have hw' : w ∈ closedBall (0 : ℂ) r := by simpa only [mem_closedBall, dist_zero_right] using hw
  have hlt : 5/2 < (halfPlaneCoord w).re := hball (closedBall_subset_ball hb' hw')
  have hs := hlt.le
  obtain ⟨z, hz, he⟩ := A.euler (halfPlaneCoord w) (by linarith)
  let L := ∑ q ∈ Finset.range (X+1), A.data.logTerm q (halfPlaneCoord w)
  have herr : ‖L - z‖ ≤ M * cutoffDecay X := A.data.tail_sum A.mass_summable hx hs hz
  have hid : A.data.germ X w - A.diskValue w =
      A.diskValue w * (Complex.exp (L-z) - 1) := by
    change A.data.pole.eval (halfPlaneCoord w) * Complex.exp L - A.U (halfPlaneCoord w) = _
    rw [diskValue, he, mul_sub, mul_one, mul_assoc, ← Complex.exp_add, add_sub_cancel]
  rw [hid, norm_mul]
  have hu := (hB w hw').trans (le_max_right 0 B)
  have he' := (Complex.norm_exp_sub_one_le (herr.trans hsmall.le)).trans
    (mul_le_mul_of_nonneg_left herr (by norm_num))
  exact (mul_le_mul hu he' (norm_nonneg _) (le_max_left _ _)).trans_eq (by ring)

end EulerMatch

end Secondgen.Admission.OddURH.WX05

end
