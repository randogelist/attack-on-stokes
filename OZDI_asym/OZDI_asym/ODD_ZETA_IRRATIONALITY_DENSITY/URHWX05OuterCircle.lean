import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Phragmen
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05CircleGrowth

/-!
# WX-05. The circle bound from the band and the Euler exterior

Take R at least four. The two linear factors of the band weight are
then bounded by 2R on the circle about 1/2. The same geometry controls
the prefactor estimate in the exterior.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter Metric TheEndOfRH
open scoped Topology

theorem radius_bounds {s : ℂ} {R : ℝ} (hr : 4 ≤ R)
    (hs : s ∈ sphere ((1 : ℂ)/2) R) :
    s.re ≤ 2*R ∧ ‖s + 2‖ ≤ 2*R ∧ ‖bandWeight s‖ ≤ (2*R)^2 := by
  have hn := norm_le_norm_sub_add s ((1 : ℂ)/2)
  rw [← dist_eq_norm, mem_sphere.mp hs, norm_div, norm_one, Complex.norm_two] at hn
  have ha := norm_add_le s (2 : ℂ)
  have hb := norm_sub_le (3 : ℂ) s
  rw [Complex.norm_two] at ha
  rw [Complex.norm_ofNat] at hb
  have hu : ‖s + 2‖ ≤ 2*R := by linarith
  have hv : ‖3 - s‖ ≤ 2*R := by linarith
  refine ⟨by linarith [Complex.re_le_norm s], hu, ?_⟩
  rw [bandWeight, norm_mul, sq]
  exact mul_le_mul hu hv (norm_nonneg _) (by linarith)

theorem weight_exp {s : ℂ} {R : ℝ} (k : ℕ) (hr : 4 ≤ R)
    (hs : s ∈ sphere ((1 : ℂ)/2) R) :
    ‖bandWeight s‖ ^ (2*k) ≤ Real.exp (k * (2*R) * Real.log (2*R)) := by
  have hp : 0 < 2*R := by linarith
  have hl := Real.log_nonneg (show 1 ≤ 2*R by linarith)
  refine (pow_le_pow_left₀ (norm_nonneg _) (radius_bounds hr hs).2.2 (2*k)).trans ?_
  calc
    ((2*R)^2)^(2*k) = Real.exp (↑(2*k : ℕ) * Real.log ((2*R)^2)) := by
      rw [Real.exp_nat_mul, Real.exp_log (pow_pos hp _)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow]
      push_cast
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) hl

namespace RightData

variable {H : StripLFamily} {m : H.Object} (B : RightData H m) {ω : ℂ} {k : ℕ}

theorem right_circle (h : B.Samples ω) (ho : B.Outer k) (hb : B.HalfBand)
    {R : ℝ} (hr : 4 ≤ R) {s : ℂ} (hs : s ∈ sphere ((1 : ℂ)/2) R) (ha : -1 ≤ s.re) :
    ‖B.glue ω s‖ ≤ Real.exp (B.total + k * (2*R) * Real.log (2*R)) := by
  rcases le_total s.re 2 with hc | hc
  · rw [Real.exp_add]
    exact (B.in_band h ho hb ha hc).trans
      (mul_le_mul_of_nonneg_left (weight_exp k hr hs) (Real.exp_pos _).le)
  · obtain ⟨hre, hu, _⟩ := radius_bounds hr hs
    have hp : 0 < ‖s + 2‖ := by
      have hh := Complex.re_le_norm (s + 2)
      norm_num at hh
      linarith
    have hn : 0 ≤ (k : ℝ) * s.re := mul_nonneg (by positivity) (by linarith)
    refine (B.exterior ho hc).trans (Real.exp_le_exp.mpr (add_le_add_right ?_ _))
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp hu) hn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre (by positivity))
        (Real.log_nonneg (by linarith)))

theorem circle_bound (h : B.Samples ω) (ho : B.Outer k) (hb : B.HalfBand)
    {R : ℝ} (hr : 4 ≤ R) {s : ℂ} (hs : s ∈ sphere ((1 : ℂ)/2) R) :
    ‖B.glue ω s‖ ≤ Real.exp (B.total + k * (2*R) * Real.log (2*R)) := by
  rcases le_or_gt (-1 : ℝ) s.re with ha | ha
  · exact B.right_circle h ho hb hr hs ha
  · have hm : mirror s ∈ sphere ((1 : ℂ)/2) R :=
      mem_sphere.mpr ((mirror_dist s).trans (mem_sphere.mp hs))
    rw [← B.mirror_norm h s]
    exact B.right_circle h ho hb hr hm (by rw [mirror_re]; linarith)

theorem growth (h : B.Samples ω) (ho : B.Outer k) (hb : B.HalfBand) :
    (B.completion h).CircleGrowth := by
  have hn := B.total_nonneg
  apply (B.completion h).growth_of_log (K := B.total + 2*k) (by positivity)
  have ht : Tendsto (fun R : ℝ => 2 * R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hl := (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_ge_atTop (4 : ℝ), hl] with R hr hR s hs
  change 1 ≤ Real.log (2*R) at hR
  refine (B.circle_bound h ho hb hr hs).trans (Real.exp_le_exp.mpr ?_)
  have hu := le_mul_of_one_le_right hn (show 1 ≤ R by linarith)
  have hv := le_mul_of_one_le_right (show 0 ≤ B.total * R by
    exact mul_nonneg hn (by linarith)) hR
  linarith

end RightData

end Secondgen.Admission.OddURH.WX05

end
