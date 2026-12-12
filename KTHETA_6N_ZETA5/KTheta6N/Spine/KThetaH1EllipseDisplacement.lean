import KTheta6N.Spine.KThetaH1EllipseModulus
import KTheta6N.Spine.KThetaH1ActualPotential

/-!
UNCOMPILED AND UNAUDITED candidate geometric edges for the ellipse route.
The complex arcsine-potential identity and clipped-to-vertical-shift
integral comparison remain unproved. This file does not establish H1.
-/

namespace KTheta.H1EllipseDisplacement
noncomputable section

/-- Pointwise clipping is bounded by vertical displacement in the plane.
The second logarithm is the Euclidean norm of u+i*rho. -/
theorem log_clipped_le_log_hypot (u rho : ℝ) (hrho : 0 < rho) :
    Real.log (max rho |u|) ≤ Real.log (Real.sqrt (u^2+rho^2)) := by
  have hs0 : 0 ≤ Real.sqrt (u^2+rho^2) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (u^2+rho^2))^2 = u^2+rho^2 :=
    Real.sq_sqrt (by positivity)
  have hright : |u| ≤ Real.sqrt (u^2+rho^2) := by
    have hsq : |u|^2 = u^2 := sq_abs u
    nlinarith [abs_nonneg u]
  have hleft : rho ≤ Real.sqrt (u^2+rho^2) := by nlinarith [sq_nonneg u]
  have hmax : max rho |u| ≤ Real.sqrt (u^2+rho^2) := max_le hleft hright
  have hpos : 0 < max rho |u| := lt_of_lt_of_le hrho (le_max_left _ _)
  exact Real.log_le_log hpos hmax

/-- Focal-distance coordinate for the segment [0,r²]. -/
def focalCoordinate (r : ℝ) (z : ℂ) : ℝ :=
  (‖z‖ + ‖z - ((r^2 : ℝ) : ℂ)‖) / r^2

theorem focalCoordinate_ge_one (r : ℝ) (hr : 0 < r) (z : ℂ) :
    1 ≤ focalCoordinate r z := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have htri := norm_sub_le z (z - ((r^2 : ℝ) : ℂ))
  have hnorm : ‖(r^2 : ℝ)‖ = r^2 := by
    rw [Real.norm_eq_abs, abs_of_pos hr2]
  have hseg : r^2 ≤ ‖z‖ + ‖z - ((r^2 : ℝ) : ℂ)‖ := by
    simpa only [sub_sub_cancel, Complex.norm_real, hnorm] using htri
  unfold focalCoordinate
  exact (one_le_div hr2).2 hseg

/-- A vertical displacement of size rho changes the coordinate by at
most 2 rho/r². -/
theorem focalCoordinate_vertical_le (r rho : ℝ) (hr : 0 < r) (hrho : 0 ≤ rho)
    (z : ℂ) :
    focalCoordinate r (z + (rho:ℂ)*Complex.I) ≤
      focalCoordinate r z + 2*rho/r^2 := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hshift : ‖(rho:ℂ)*Complex.I‖ = rho := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrho,
      Complex.norm_I, mul_one]
  have h1 := norm_add_le z ((rho:ℂ)*Complex.I)
  have h2 := norm_add_le (z - ((r^2 : ℝ) : ℂ)) ((rho:ℂ)*Complex.I)
  rw [hshift] at h1 h2
  have hrewrite : z + (rho:ℂ)*Complex.I - ((r^2 : ℝ) : ℂ) =
      (z - ((r^2 : ℝ) : ℂ)) + (rho:ℂ)*Complex.I := by ring
  unfold focalCoordinate
  rw [hrewrite]
  have hsum : ‖z+(rho:ℂ)*Complex.I‖ +
      ‖(z-((r^2:ℝ):ℂ))+(rho:ℂ)*Complex.I‖ ≤
      (‖z‖+‖z-((r^2:ℝ):ℂ)‖)+2*rho := by linarith
  have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hr2)
  rw [add_div] at hdiv
  simpa only [add_div] using hdiv

/-- The uniform lower floor holds for all ten frozen radii. -/
theorem comparison_radius_floor (j : Fin 10) :
    (3/40 : ℝ) ≤ MoEnergyAmend.comparisonRadius j := by
  fin_cases j <;> norm_num [MoEnergyAmend.comparisonRadius, Frontier.Arch.radii]

/-- The displacement used by H1 is small enough uniformly for n ≥ 10. -/
theorem actual_increment_small (n : ℕ) (hn : 10 ≤ n) (j : Fin 10) :
    2 * H1ActualBlocks.radius n / (MoEnergyAmend.comparisonRadius j)^2 ≤ 1/16 := by
  have hnR : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hK : (80:ℝ) ≤ 8*(n:ℝ) := by linarith
  have hKpos : (0:ℝ) < 8*(n:ℝ) := by linarith
  have hK2 : (6400:ℝ) ≤ (8*(n:ℝ))^2 := by
    nlinarith [sq_nonneg (8*(n:ℝ)-80)]
  have hρ : H1ActualBlocks.radius n ≤ (1/6400:ℝ) := by
    unfold H1ActualBlocks.radius
    rw [← one_div]
    apply (div_le_iff₀ (show 0 < (8*(n:ℝ))^2 by positivity)).2
    nlinarith
  have hr := comparison_radius_floor j
  have hr2 : (9/1600:ℝ) ≤ (MoEnergyAmend.comparisonRadius j)^2 := by
    nlinarith [sq_nonneg (MoEnergyAmend.comparisonRadius j - 3/40)]
  have hrpos : 0 < (MoEnergyAmend.comparisonRadius j)^2 := by linarith
  apply (div_le_iff₀ hrpos).2
  nlinarith

end
end KTheta.H1EllipseDisplacement
