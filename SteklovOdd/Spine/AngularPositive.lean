import Spine.AngularDefs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! The angular quadratic form is the integral along a ray of two
squares, with the polar area factor. The constant mode contributes zero. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem radial_moment (k : ℕ) :
    (∫ r in (0 : ℝ)..1, r ^ k) = 1 / ((k : ℝ) + 1) := by
  have hd (t : ℝ) :
      HasDerivAt (fun r : ℝ => r ^ (k + 1)) (((k : ℝ) + 1) * t ^ k) t := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) t
  have hk : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos
  rw [eq_div_iff hk.ne', mul_comm,
    ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((continuous_const.mul (continuous_pow k)).intervalIntegrable _ _),
    one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]

noncomputable def radialMonomial (n : ℕ) (r : ℝ) : ℝ := (n : ℝ) * r ^ (n - 1)

private theorem radialMonomial_continuous (n : ℕ) : Continuous (radialMonomial n) :=
  continuous_const.mul (continuous_pow _)

theorem angularWeight_integral (n m : ℕ) :
    (∫ r in (0 : ℝ)..1, r * (radialMonomial n r * radialMonomial m r)) =
      angularWeight n m := by
  cases n with
  | zero => simp [radialMonomial, angularWeight]
  | succ n =>
    cases m with
    | zero => simp [radialMonomial, angularWeight]
    | succ m =>
      have he (r : ℝ) : r * (radialMonomial (n + 1) r * radialMonomial (m + 1) r) =
          (((n : ℝ) + 1) * ((m : ℝ) + 1)) * r ^ (n + m + 1) := by
        simp only [radialMonomial, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
          pow_add, pow_one]
        ring
      change (∫ r in (0 : ℝ)..1, r * (radialMonomial (n + 1) r * radialMonomial (m + 1) r)) =
        angularWeight (n + 1) (m + 1)
      simp only [he]
      rw [intervalIntegral.integral_const_mul, radial_moment, angularWeight]
      have h : (n : ℝ) + m + 1 + 1 = ((n : ℝ) + 1) + ((m : ℝ) + 1) := by ring
      simp only [Nat.cast_add, Nat.cast_one, h, ← mul_div_assoc, mul_one]

/-- Polynomial in the radius for one polar component of the gradient. -/
noncomputable def radialComponent (s : Finset ℕ) (u : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ n ∈ s, radialMonomial n r * u n

theorem radialComponent_continuous (s : Finset ℕ) (u : ℕ → ℝ) :
    Continuous (radialComponent s u) := by
  unfold radialComponent
  refine continuous_finsetSum s ?_
  exact fun n _ => (radialMonomial_continuous n).mul continuous_const

theorem radialComponent_sq_integral (s : Finset ℕ) (u : ℕ → ℝ) :
    (∫ r in (0 : ℝ)..1, r * radialComponent s u r ^ 2) =
      ∑ n ∈ s, ∑ m ∈ s, angularWeight n m * (u n * u m) := by
  let D (n m : ℕ) (r : ℝ) := (u n * u m) * (r * (radialMonomial n r * radialMonomial m r))
  have hc (n m : ℕ) : Continuous (D n m) :=
    continuous_const.mul (continuous_id.mul
      ((radialMonomial_continuous n).mul (radialMonomial_continuous m)))
  have hs (n : ℕ) : Continuous (fun r => ∑ m ∈ s, D n m r) := by
    refine continuous_finsetSum s ?_
    exact fun m _ => hc n m
  have he (r : ℝ) : r * radialComponent s u r ^ 2 = ∑ n ∈ s, ∑ m ∈ s, D n m r := by
    unfold radialComponent
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    refine Finset.sum_congr rfl ?_
    intro m _
    unfold D
    ring
  simp only [he]
  rw [intervalIntegral.integral_finsetSum (s := s) (f := fun n r => ∑ m ∈ s, D n m r)
    (fun n _ => (hs n).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [intervalIntegral.integral_finsetSum (s := s) (f := D n)
    (fun m _ => (hc n m).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl ?_
  intro m _
  unfold D
  rw [intervalIntegral.integral_const_mul, angularWeight_integral, mul_comm]

noncomputable def radialCoeff (p : TrigPoly) (x : ℝ) (n : ℕ) : ℝ :=
  p.1 n * Real.cos (n * x) + sineCoeff p n * Real.sin (n * x)

noncomputable def tangentialCoeff (p : TrigPoly) (x : ℝ) (n : ℕ) : ℝ :=
  sineCoeff p n * Real.cos (n * x) - p.1 n * Real.sin (n * x)

/-- Radial and tangential components, integrated with polar area measure. -/
theorem angularEnergy_radial (p : TrigPoly) (x : ℝ) :
    angularEnergy p x = ∫ r in (0 : ℝ)..1, r *
      (radialComponent (angularSupport p) (radialCoeff p x) r ^ 2 +
       radialComponent (angularSupport p) (tangentialCoeff p x) r ^ 2) := by
  have hi (u : ℕ → ℝ) :
      IntervalIntegrable (fun r => r * radialComponent (angularSupport p) u r ^ 2) volume 0 1 :=
    (continuous_id.mul ((radialComponent_continuous _ u).pow 2)).intervalIntegrable _ _
  simp only [mul_add]
  rw [intervalIntegral.integral_add (hi (radialCoeff p x)) (hi (tangentialCoeff p x)),
    radialComponent_sq_integral,
    radialComponent_sq_integral, ← Finset.sum_add_distrib]
  unfold angularEnergy
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  simp only [angularEntry, sub_mul, Real.cos_sub, Real.sin_sub]
  unfold radialCoeff tangentialCoeff
  ring

theorem angularEnergy_nonneg (p : TrigPoly) (x : ℝ) : 0 ≤ angularEnergy p x := by
  rw [angularEnergy_radial]
  exact intervalIntegral.integral_nonneg zero_le_one fun r hr =>
    mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _))

end SteklovOdd
