import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMoments
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuation to a strip using bounded binomial differences

The substitution w = -z²/(1-z²) sends the strip |Re z| < 3/5
inside the unit disk. The distance to the boundary gives a quadratic
bound there for the transformed generating function.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter Set
open scoped Topology NNReal ENNReal

def stripSeries (d : ℕ → ℂ) (z : ℂ) : ℂ :=
  z^2 / (1 - z^2) * ∑' k : ℕ, delta d k * (-(z^2 / (1 - z^2)))^k

private theorem strip_gap {z : ℂ} (hz : |z.re| < 3/5) :
    1/16 ≤ ‖1 - z^2‖ - ‖z^2‖ := by
  have ha : z.re^2 ≤ (3/5:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz.le 2
  have he : ‖1 - z^2‖^2 - ‖z^2‖^2 = 1 - 2*z.re^2 + 2*z.im^2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one,
      one_mul, Complex.conj_re, pow_two z, Complex.mul_re]
    ring
  have hu : ‖1 - z^2‖ ≤ 1 + ‖z^2‖ := by simpa only [norm_one] using norm_sub_le (1:ℂ) (z^2)
  have hsq : ‖z^2‖ = z.re^2 + z.im^2 := by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hpos : 0 < ‖1 - z^2‖ + ‖z^2‖ := by
    have hs := norm_add_le (1-z^2) (z^2)
    rw [sub_add_cancel, norm_one] at hs
    exact zero_lt_one.trans_le hs
  apply (mul_le_mul_iff_left₀ hpos).mp
  nlinarith only [he, hu, hsq, ha, sq_nonneg z.im]


theorem bounded_power_series {b : ℕ → ℂ} {B : ℝ} (hb : ∀ k, ‖b k‖ ≤ B) :
    HasFPowerSeriesOnBall (fun w : ℂ => ∑' k : ℕ, b k * w^k)
      (FormalMultilinearSeries.ofScalars ℂ b) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ b
  have hr : 1 ≤ p.radius := by
    simpa using p.le_radius_of_bound B (r := (1:ℝ≥0)) (fun k => by
      simpa only [p, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
        using hb k)
  have he : p.sum = (fun w : ℂ => ∑' k : ℕ, b k * w^k) := by
    funext w
    change FormalMultilinearSeries.ofScalarsSum b w = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp only [smul_eq_mul]
  rw [← he]
  exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).mono zero_lt_one hr

private theorem strip_den {z : ℂ} (hz : |z.re| < 3/5) :
    1-z^2 ≠ 0 ∧ ‖-(z^2/(1-z^2))‖ < 1 := by
  have h := strip_gap hz
  have hp : 0 < ‖1-z^2‖ := by linarith [norm_nonneg (z^2)]
  refine ⟨norm_pos_iff.mp hp, ?_⟩
  rw [norm_neg, norm_div, div_lt_one hp]
  linarith

theorem strip_diff {d : ℕ → ℂ} {B : ℝ} (hb : ∀ k, ‖delta d k‖ ≤ B)
    {z : ℂ} (hz : |z.re| < 3/5) : DifferentiableAt ℂ (stripSeries d) z := by
  let v := fun t : ℂ => t^2 / (1 - t^2)
  obtain ⟨hne, hv⟩ := strip_den hz
  have hmem : -v z ∈ Metric.eball (0:ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    exact hv
  have ha := ((bounded_power_series hb).analyticAt_of_mem hmem).differentiableAt
  have hv' : DifferentiableAt ℂ v z :=
    (differentiableAt_id.pow 2).div (differentiableAt_const _ |>.sub
      (differentiableAt_id.pow 2)) hne
  have hcomp := ha.comp z (f := fun t => -v t) hv'.neg
  exact hv'.mul hcomp

private theorem strip_cost {A D B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hg : 1/16 ≤ D-A) :
    A/D * (B * (1-A/D)⁻¹) ≤ 16 * B * A := by
  have hd : 0 < D := by linarith
  have ht : 0 < D-A := by linarith
  calc
    _ = B*A / (D-A) := by
      rw [show 1-A/D = (D-A)/D by rw [sub_div, div_self hd.ne']]
      field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ ht]
      calc
        _ = 16 * B * A * (1/16) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)

theorem strip_growth {d : ℕ → ℂ} {B : ℝ} (hb : ∀ k, ‖delta d k‖ ≤ B)
    {z : ℂ} (hz : |z.re| < 3/5) : ‖stripSeries d z‖ ≤ 16 * B * ‖z‖^2 := by
  have hB := (norm_nonneg _).trans (hb 0)
  let v := -(z^2/(1-z^2))
  have hv : ‖v‖ < 1 := (strip_den hz).2
  have hs := (hasSum_geometric_of_lt_one (norm_nonneg v) hv).mul_left B
  have hu : ‖∑' k : ℕ, delta d k * v^k‖ ≤ B * (1-‖v‖)⁻¹ := by
    apply tsum_of_norm_bounded hs
    intro k
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hb k) (by positivity)
  rw [stripSeries, norm_mul]
  refine (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans ?_
  unfold v
  rw [norm_neg, norm_div, ← norm_pow]
  exact strip_cost (norm_nonneg _) hB (strip_gap hz)

#print axioms strip_diff
#print axioms strip_growth

end Secondgen.Admission.OddURH

end
