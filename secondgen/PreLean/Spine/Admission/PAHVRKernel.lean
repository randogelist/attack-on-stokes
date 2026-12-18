import PreLean.Spine.Admission.PAHVRTrace
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
The Poisson trace can be differentiated term by term away from the boundary.
On x > 3/2 each positive-order derivative is bounded by a constant times
the reference summand from the AHVR character witness.
-/
noncomputable section

namespace Secondgen.Admission
open Filter AHVR.PrimeReconstruction
open scoped Topology

private def pole (t : ℝ) (z : ℂ) : ℂ := z - ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I

private def coeff (m : ℕ) : ℂ := (-1 : ℂ) ^ m * (m.factorial : ℂ)

/-- Derivative of order m of the real Poisson kernel at width x - 1/2. -/
def ahvrKernel (m : ℕ) (x t : ℝ) : ℝ :=
  (coeff m * (pole t x)⁻¹ ^ (m + 1)).re

private theorem pole_re (x t : ℝ) : (pole t x).re = x - 1 / 2 := by
  simp [pole]

private theorem pole_sq (x t : ℝ) :
    Complex.normSq (pole t x) = (x - 1 / 2) ^ 2 + t ^ 2 := by
  rw [pole, ← Complex.ofReal_sub, Complex.normSq_add_mul_I]

private theorem pole_ne {x : ℝ} (hx : 3 / 2 < x) (t : ℝ) : pole t x ≠ 0 := by
  intro h
  have he := pole_re x t
  rw [h, Complex.zero_re] at he
  linarith

theorem ahvrKernel_continuous (m : ℕ) {x : ℝ} (hx : 3 / 2 < x) :
    Continuous (ahvrKernel m x) := by
  have hc : Continuous (fun t : ℝ => pole t x) := by unfold pole; fun_prop
  exact Complex.continuous_re.comp
    (continuous_const.mul ((hc.inv₀ (pole_ne hx)).pow (m + 1)))

theorem ahvrKernel_zero (x t : ℝ) :
    ahvrKernel 0 x t = (x - 1 / 2) / (t ^ 2 + (x - 1 / 2) ^ 2) := by
  simp only [ahvrKernel, coeff, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
    zero_add, pow_one, Complex.inv_re, pole_re, pole_sq]
  rw [add_comm ((x - 1 / 2) ^ 2)]

private theorem kernel_deriv (m : ℕ) (t : ℝ) {x : ℝ} (hx : 3 / 2 < x) :
    HasDerivAt (fun y => ahvrKernel m y t) (ahvrKernel (m + 1) x t) x := by
  have h : HasDerivAt (pole t) 1 (x : ℂ) :=
    ((hasDerivAt_id' (x : ℂ)).sub_const ((1 / 2 : ℝ) : ℂ)).add_const (t * Complex.I)
  have he : HasDerivAt (fun z : ℂ => coeff m * (pole t z)⁻¹ ^ (m + 1))
      (coeff (m + 1) * (pole t x)⁻¹ ^ (m + 1 + 1)) (x : ℂ) := by
    have hd := ((h.fun_inv (pole_ne hx t)).fun_pow (m + 1)).const_mul (coeff m)
    have hcoeff : coeff (m + 1) * (pole t x)⁻¹ ^ (m + 1 + 1) =
        coeff m * (((m + 1 : ℕ) : ℂ) * (pole t x)⁻¹ ^ m * (-1 / pole t x ^ 2)) := by
      rw [div_eq_mul_inv, ← inv_pow]
      simp only [coeff, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring
    rw [hcoeff]
    exact hd
  exact he.real_of_complex

private theorem kernel_bound (m : ℕ) {x : ℝ} (hx : 3 / 2 < x) (t : ℝ) :
    ‖ahvrKernel (m + 1) x t‖ ≤ ‖coeff (m + 1)‖ * (1 / (1 + t ^ 2)) := by
  have hs : 1 + t ^ 2 ≤ ‖pole t x‖ ^ 2 := by
    rw [Complex.sq_norm, pole_sq]
    exact add_le_add (one_le_pow₀ (by linarith : 1 ≤ x - 1 / 2)) le_rfl
  have hn : 1 ≤ ‖pole t x‖ := by nlinarith [norm_nonneg (pole t x), sq_nonneg t]
  unfold ahvrKernel
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_pow, norm_inv]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hpow := pow_le_pow_of_le_one (inv_nonneg.mpr (norm_nonneg (pole t x)))
    (inv_le_one_of_one_le₀ hn) (show 2 ≤ m + 1 + 1 by omega)
  refine hpow.trans ?_
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hs

theorem ahvrKernel_succ_bound (m : ℕ) {x : ℝ} (hx : 3 / 2 < x) (t : ℝ) :
    ‖ahvrKernel (m + 1) x t‖ ≤ ((m + 1).factorial : ℝ) * (1 / (1 + t ^ 2)) := by
  simpa [coeff, norm_mul, norm_pow] using kernel_bound m hx t

variable {ι : Type} {γ : ι → ℝ}
  (W : AHVR.CharacterWitness (1 : DirichletCharacter ℂ 1) ι γ)

include W in
theorem ahvrKernel_summable (m : ℕ) {x : ℝ} (hx : 3 / 2 < x) :
    Summable (fun j => ahvrKernel m x (γ j)) := by
  cases m with
  | zero =>
    simpa only [ahvrKernel_zero, zero_sub, neg_sq] using
      (poissonIdentity_of_characterWitness W 0 (x - 1 / 2) (by linarith)).summable
  | succ m =>
    exact Summable.of_norm_bounded (W.referenceSummable.mul_left ‖coeff (m + 1)‖)
      (fun j => kernel_bound m hx (γ j))

include W in
private theorem kernel_sum_deriv (m : ℕ) {x : ℝ} (hx : 3 / 2 < x) :
    HasDerivAt (fun y : ℝ => ∑' j, ahvrKernel m y (γ j))
      (∑' j, ahvrKernel (m + 1) x (γ j)) x :=
  hasDerivAt_tsum_of_isPreconnected
    (g := fun j y => ahvrKernel m y (γ j))
    (g' := fun j y => ahvrKernel (m + 1) y (γ j))
    (W.referenceSummable.mul_left ‖coeff (m + 1)‖)
    (isOpen_Ioi (a := (3 / 2 : ℝ))) isPreconnected_Ioi
    (fun j _ hy => kernel_deriv m (γ j) hy)
    (fun j _ hy => kernel_bound m hy (γ j)) hx (ahvrKernel_summable W m hx) hx

include W in
theorem ahvrTrace_eq_kernel_sum (m : ℕ) {x : ℝ} (hx : 3 / 2 < x) :
    iteratedDeriv m (ahvrTrace γ) x = ((∑' j, ahvrKernel m x (γ j) : ℝ) : ℂ) := by
  induction m generalizing x with
  | zero => simp only [iteratedDeriv_zero, ahvrTrace, ahvrKernel_zero]
  | succ m ih =>
    have he : iteratedDeriv m (ahvrTrace γ) =ᶠ[𝓝 x]
        fun y => ((∑' j, ahvrKernel m y (γ j) : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih hy
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (kernel_sum_deriv W m hx).ofReal_comp.deriv

end Secondgen.Admission
