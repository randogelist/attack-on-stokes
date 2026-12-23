import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Reconstruction on the real unit interval from the natural moments. -/
set_option autoImplicit false
namespace GPArithmetic.M40.RR
noncomputable section
open MeasureTheory intervalIntegral

def moment (f : ℝ → ℝ) (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ n * f x

theorem moment_unique_zero (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Icc 0 1))
    (hm : ∀ n : ℕ, moment f n = 0) : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0 := by
  have intP (p : Polynomial ℝ) :
      IntervalIntegrable (fun x => p.eval x * f x) volume 0 1 :=
    (p.continuous.continuousOn.mul hc).intervalIntegrable_of_Icc zero_le_one
  have hp (p : Polynomial ℝ) : (∫ x in (0 : ℝ)..1, p.eval x * f x) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q h₁ h₂ =>
      simp only [Polynomial.eval_add, add_mul]
      rw [integral_add (intP p) (intP q), h₁, h₂, add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, mul_assoc]
      rw [intervalIntegral.integral_const_mul, show (∫ x in (0 : ℝ)..1, x ^ n * f x) = 0 from hm n, mul_zero]
  intro z hz
  by_contra hn
  have hsq : ContinuousOn (fun x => f x ^ 2) (Set.Icc 0 1) := hc.pow 2
  let c := ∫ x in (0 : ℝ)..1, f x ^ 2
  have hcpos : 0 < c := by
    have h := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one (continuousOn_const (c := (0 : ℝ))) hsq
      (fun x _ => sq_nonneg _) ⟨z, hz, sq_pos_of_ne_zero hn⟩
    simpa [c] using h
  let ε := min 1 (c / 2)
  have he : 0 < ε := lt_min zero_lt_one (by linarith)
  have hes : ε ^ 2 < c := by
    have h1 : ε ≤ 1 := min_le_left _ _
    have h2 : ε ≤ c / 2 := min_le_right _ _
    nlinarith
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn 0 1 f hc ε he
  have hint : IntervalIntegrable (fun x => 2 * (p.eval x * f x)) volume 0 1 :=
    (intP p).const_mul 2
  have hconst : IntervalIntegrable (fun _ : ℝ => ε ^ 2) volume 0 1 :=
    intervalIntegrable_const
  have hbound : c ≤ ∫ x in (0 : ℝ)..1, 2 * (p.eval x * f x) + ε ^ 2 := by
    refine integral_mono_on zero_le_one (hsq.intervalIntegrable_of_Icc zero_le_one)
      (hint.add hconst) ?_
    intro x hx
    have h := abs_lt.mp (hp' x hx)
    nlinarith only [sq_nonneg (p.eval x),
      mul_nonneg (sub_nonneg.mpr h.1.le) (sub_nonneg.mpr h.2.le)]
  rw [integral_add hint hconst, intervalIntegral.integral_const_mul, hp, intervalIntegral.integral_const,
    sub_zero, one_smul, mul_zero, zero_add] at hbound
  exact hes.not_ge hbound

theorem moment_unique {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ n : ℕ, moment f n = moment g n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : f x = g x := by
  apply sub_eq_zero.mp
  refine moment_unique_zero (fun t => f t - g t) (hf.sub hg) ?_ x hx
  intro n
  have hp : ContinuousOn (fun t : ℝ => t ^ n) (Set.Icc 0 1) :=
    (continuous_id.pow n).continuousOn
  simp only [moment, mul_sub]
  have hi (u : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc 0 1)) :
      IntervalIntegrable (fun t => t ^ n * u t) volume 0 1 :=
    (hp.mul hu).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_sub (hi f hf) (hi g hg)]
  exact sub_eq_zero.mpr (h n)

#print axioms moment_unique
end
end GPArithmetic.M40.RR
