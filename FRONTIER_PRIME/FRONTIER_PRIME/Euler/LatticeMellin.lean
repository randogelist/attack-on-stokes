import FRONTIER_PRIME.Euler.ScalePair
import FRONTIER_PRIME.Euler.ScaleMoment
import FRONTIER_PRIME.Euler.EpsteinSum

/-! The Mellin transform of a Gaussian lattice theta sum with the zero
term removed. Every interchange is over a summable family of integrals. -/
namespace FrontierPrime.Expanded
open MeasureTheory
set_option autoImplicit false
noncomputable section

variable {d : Type} [Fintype d] [Nonempty d]

def radialFactor (D x : ℝ) : ℝ :=
  D / 2 * Real.Gamma (D / 2 * x) * Real.exp (-(D / 2 * Real.log Real.pi) * x)

theorem radial_factor {D R x : ℝ} (hr : 0 < R) :
    radialMoment D R x = radialFactor D x * R ^ (-D * x) := by
  unfold radialMoment radialFactor
  rw [Real.log_mul Real.pi_ne_zero (pow_ne_zero _ hr.ne'), Real.log_pow,
    Real.rpow_def_of_pos hr, mul_assoc (_ * _) (Real.exp _), ← Real.exp_add]
  push_cast
  ring_nf

theorem scale_theta_eq (A : LatticeFrame d) (t : ℝ) :
    latticeTheta (scaleFrame A t) - 1 =
      ∑' n : NZ d, radialTerm (Fintype.card d) (radius A n) t := by
  let v (n : d → ℤ) := fun i => (n i : ℝ)
  let f (n : d → ℤ) := Real.exp (-Real.pi * ‖scaleFrame A t (v n)‖^2)
  have hs : Summable f := by
    apply Complex.summable_ofReal.mp
    simpa only [f, v, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_exp] using (gaussian_series (scaleFrame A t)).1
  have h0 : f 0 = 1 := by
    rw [show f 0 = Real.exp (-Real.pi * ‖scaleFrame A t 0‖^2) by
      have hv : v 0 = 0 := by ext; simp [v]
      unfold f
      rw [hv]]
    simp
  change (∑' n, f n) - 1 = _
  rw [← hs.tsum_subtype_add_tsum_subtype_compl {0}, tsum_singleton, h0, add_sub_cancel_left]
  refine tsum_congr fun n => ?_
  unfold f v
  rw [scaleFrame_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  rfl

theorem epstein_pos (A : LatticeFrame d) {x : ℝ} (hx : 2 ≤ x) : 0 < epsteinSum A x := by
  let j : NZ d := ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Classical.arbitrary d))⟩
  have hj : 0 < radius A j ^ (-(Fintype.card d : ℝ) * x) :=
    Real.rpow_pos_of_pos (radius_pos A j) _
  exact hj.trans_le ((epstein_summable A hx).le_tsum j
    (fun n _ => (Real.rpow_pos_of_pos (radius_pos A n) _).le))

theorem lattice_mellin (A : LatticeFrame d) {x : ℝ} (hx : 2 ≤ x) :
    Integrable (fun t => (latticeTheta (scaleFrame A t) - 1) * Real.exp (x * t)) ∧
    (∫ t, (latticeTheta (scaleFrame A t) - 1) * Real.exp (x * t)) =
      radialFactor (Fintype.card d) x * epsteinSum A x := by
  let D := (Fintype.card d : ℝ)
  have hd : 0 < D := by unfold D; positivity
  let F (n : NZ d) (t : ℝ) := radialTerm D (radius A n) t * Real.exp (x * t)
  have hi (n : NZ d) : Integrable (F n) := (radial_moment hd (radius_pos A n) hx).1
  have he (n : NZ d) : (∫ t, F n t) = radialFactor D x * radius A n ^ (-D * x) :=
    (radial_moment hd (radius_pos A n) hx).2.trans (radial_factor (radius_pos A n))
  have hs : Summable (fun n : NZ d => ∫ t, ‖F n t‖) := by
    refine ((epstein_summable A hx).mul_left (radialFactor D x)).congr ?_
    intro n
    have hh (t : ℝ) : ‖F n t‖ = F n t :=
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    simp_rw [hh]
    exact (he n).symm
  have ht := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [he] at ht
  rw [tsum_mul_left] at ht
  have heq : (fun t => (latticeTheta (scaleFrame A t) - 1) * Real.exp (x * t)) =
      fun t => ∑' n, F n t := by
    funext t
    rw [scale_theta_eq, ← tsum_mul_right]
  rw [heq]
  refine ⟨?_, ht.symm⟩
  by_contra h
  have hh : 0 < radialFactor D x := by
    have hg := Real.Gamma_pos_of_pos (show 0 < D / 2 * x from
      mul_pos (half_pos hd) (by linarith))
    unfold radialFactor
    positivity
  exact (mul_pos hh (epstein_pos A hx)).ne' (ht.trans (integral_undef h))

end
end FrontierPrime.Expanded
