import RHRedWeakPNT.M40.Moments
import M149.ZeroFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Sample the Poisson kernel at s = n+3 with the two elementary pole
corrections. The moments determine the continuous spectral profile.
The ordinates are arbitrary reals repeated according to multiplicity.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace GPArithmetic.M40.RR
noncomputable section
open _root_.M149 MeasureTheory

def line (t : ℝ) : ℂ := ⟨1 / 2, t⟩

def poisson (s t : ℝ) : ℝ := (s - 1 / 2) / ((s - 1 / 2) ^ 2 + t ^ 2)

def weight (t : ℝ) := 2 * poisson 2 t

def sample (s t : ℝ) : ℝ :=
  poisson s t / (s * (s + 1)) + poisson 1 t / s - poisson 2 t / (s + 1)

def wave (t x : ℝ) : ℝ :=
  (((x : ℂ) ^ (2 - line t)) / (line t * (line t + 1))).re

theorem poisson_eq (s t : ℝ) :
    poisson s t = (((s : ℂ) - line t)⁻¹).re := by
  rw [Complex.inv_re]
  simp [poisson, Complex.normSq_apply, line, pow_two]

private theorem partial_fractions (s t : ℝ) (hs : 2 ≤ s) :
    sample s t = (1 / ((s : ℂ) - line t) / (line t * (line t + 1))).re := by
  let z := line t
  have h0 : z ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [z,line] at this
  have h1 : z + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [z,line] at this
  have h2 : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by linarith)
  have h3 : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast (show s + 1 ≠ 0 by linarith)
  have h4 : (s : ℂ) - z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [z,line] at this
    linarith
  have e : 1 / ((s : ℂ) - z) / (z * (z + 1)) =
      ((s : ℂ) - z)⁻¹ / ((s : ℂ) * (s + 1)) + z⁻¹ / s - (z + 1)⁻¹ / (s + 1) := by
    field_simp
    <;> ring
  have a : (z⁻¹).re = poisson 1 t := by
    norm_num [Complex.inv_re, Complex.normSq_apply, poisson, z, line, pow_two]
  have b : ((z + 1)⁻¹).re = poisson 2 t := by
    norm_num [Complex.inv_re, Complex.normSq_apply, poisson, z, line, pow_two]
  change sample s t = (1 / ((s : ℂ) - z) / (z * (z + 1))).re
  rw [e, show (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) by simp, ← Complex.ofReal_mul,
    Complex.sub_re, Complex.add_re, Complex.div_ofReal_re, Complex.div_ofReal_re,
    Complex.div_ofReal_re, a, b]
  simp only [sample, poisson_eq s, z]

theorem wave_continuous (t : ℝ) : Continuous (wave t) :=
  Complex.continuous_re.comp ((Complex.continuous_ofReal_cpow_const
    (y := 2 - line t) (by norm_num [line])).div_const _)

theorem wave_le (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖wave t x‖ ≤ (x * Real.sqrt x) * weight t := by
  have h := critical_weight (ρ := line t) rfl (y := 1) zero_lt_one
  have h' : 1 / ‖line t * (line t + 1)‖ ≤ weight t := by
    simpa [weight, poisson_eq, mass, norm_div] using h
  have he : (2 - line t).re = 1 + 1 / 2 := by norm_num [line]
  unfold wave
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_nonneg hx (by rw [he]; norm_num),
    he, Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h' (by positivity)

theorem moment_wave (t : ℝ) (n : ℕ) :
    moment (wave t) n = sample ((n : ℝ) + 3) t := by
  let r : ℂ := (n : ℂ) + (2 - line t)
  let d := line t * (line t + 1)
  have hr : 0 < r.re := by simp [r,line]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne : r + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hi : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ r / d) volume 0 1 :=
    ((Complex.continuous_ofReal_cpow_const hr).div_const d).intervalIntegrable _ _
  calc
    _ = ∫ x in (0 : ℝ)..1, ((x : ℂ) ^ r / d).re := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
      dsimp only [wave, r, d]
      rw [Complex.cpow_add _ _ hx0, Complex.cpow_natCast, mul_div_assoc,
        ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    _ = ((∫ x in (0 : ℝ)..1, (x : ℂ) ^ r / d)).re :=
      Complex.reCLM.intervalIntegral_comp_comm hi
    _ = _ := by
      rw [intervalIntegral.integral_div, integral_cpow (Or.inl (by linarith : -1 < r.re)),
        Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow, Complex.zero_cpow hne,
        sub_zero, partial_fractions _ _ (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      have h : r + 1 = (((n : ℝ) + 3 : ℝ) : ℂ) - line t := by
        unfold r
        push_cast
        ring
      rw [h]

def spectrum (γ : ℕ → ℝ) (x : ℝ) := ∑' i, wave (γ i) x

variable {γ : ℕ → ℝ}

private theorem wave_uniform (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖wave t x‖ ≤ weight t := by
  have h := Real.sqrt_le_sqrt hx.2
  rw [Real.sqrt_one] at h
  refine (wave_le t hx.1).trans (mul_le_of_le_one_left ?_ ?_)
  · unfold weight poisson
    positivity
  · exact mul_le_one₀ hx.2 (Real.sqrt_nonneg _) h

theorem spectrum_continuous (hw : Summable (fun i => weight (γ i))) :
    ContinuousOn (spectrum γ) (Set.Icc 0 1) :=
  continuousOn_tsum (fun i => (wave_continuous (γ i)).continuousOn)
    hw (fun i _ hx => wave_uniform (γ i) hx)

theorem moment_spectrum (hw : Summable (fun i => weight (γ i))) (n : ℕ) :
    HasSum (fun i => sample ((n : ℝ) + 3) (γ i)) (moment (spectrum γ) n) := by
  let F (i : ℕ) (x : ℝ) := x ^ n * wave (γ i) x
  have hF (i : ℕ) : Continuous (F i) :=
    (continuous_id.pow n).mul (wave_continuous (γ i))
  have hs : HasSum (fun i => moment (wave (γ i)) n) (moment (spectrum γ) n) := by
    simp only [moment, intervalIntegral.integral_of_le zero_le_one]
    refine hasSum_integral_of_dominated_convergence (F := F)
      (fun i _ => weight (γ i)) (fun i => (hF i).aestronglyMeasurable) ?_
      (Filter.Eventually.of_forall fun _ => hw) (integrable_const _) ?_
    · intro i
      filter_upwards [ae_restrict_mem (show MeasurableSet (Set.Ioc (0 : ℝ) 1) from measurableSet_Ioc)] with x hx
      unfold F
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1.le _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1.le hx.2)).trans
        (wave_uniform _ ⟨hx.1.le,hx.2⟩)
    · filter_upwards [ae_restrict_mem (show MeasurableSet (Set.Ioc (0 : ℝ) 1) from measurableSet_Ioc)] with x hx
      have h : Summable (fun i => wave (γ i) x) :=
        Summable.of_norm_bounded hw (fun i => wave_uniform _ ⟨hx.1.le,hx.2⟩)
      exact h.hasSum.mul_left (x ^ n)
  simpa only [moment_wave] using hs

#print axioms moment_spectrum
end
end GPArithmetic.M40.RR
