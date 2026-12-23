import RHRedWeakPNT.M40.Exchange
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Prime profile on the closed interval. At each x > 0 its sum truncates
at floor (1/x). At zero the summable majorant from the logarithmic
derivative at two gives continuity without a prime number theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace GPArithmetic.M40.BridgeDraft

open GPArithmetic.M149 GPArithmetic.M40.RR MeasureTheory

private def primeCoeff (q : ℕ) [NeZero q] (m : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q, (primitiveValue m χ).re) * ArithmeticFunction.vonMangoldt m

private theorem primeCoeff_nonneg (q : ℕ) [NeZero q] (m : ℕ) : 0 ≤ primeCoeff q m :=
  mul_nonneg (primitiveValue_sum_nonneg q m) ArithmeticFunction.vonMangoldt_nonneg

private theorem primeCoeff_summable (q : ℕ) [NeZero q] :
    Summable (fun m : ℕ => primeCoeff q m / (m : ℝ)^2) := by
  let f := fun (χ : DirichletCharacter ℂ q) (m : ℕ) =>
    (primitiveValue m χ).re * ArithmeticFunction.vonMangoldt m / (m : ℝ)^2
  have h : HasSum (fun m : ℕ => ∑ χ : DirichletCharacter ℂ q, f χ m) (-primitiveSlope q) := by
    unfold primitiveSlope
    rw [← Finset.sum_neg_distrib]
    refine hasSum_sum (f := f) fun χ _ => ?_
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact slope_expansion χ.primitiveCharacter
  refine h.summable.congr fun m => ?_
  simp only [f, primeCoeff, Finset.sum_mul, Finset.sum_div]

private def primeTent (q : ℕ) [NeZero q] (m : ℕ) (x : ℝ) : ℝ :=
  primeCoeff q m * (x^2 * max (1 - (m : ℝ)*x) 0)

private theorem primeTent_cont (q : ℕ) [NeZero q] (m : ℕ) :
    Continuous (primeTent q m) := by
  unfold primeTent
  fun_prop

private theorem primeTent_bound (q : ℕ) [NeZero q] (m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖primeTent q m x‖ ≤ primeCoeff q m / (m : ℝ)^2 := by
  have hc := primeCoeff_nonneg q m
  unfold primeTent
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg hc (mul_nonneg (sq_nonneg _) (le_max_right _ _)))]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [primeCoeff]
  have hm' : (0 : ℝ) < m := by positivity
  by_cases h : 1 ≤ (m : ℝ)*x
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, mul_zero]
    exact div_nonneg hc (sq_nonneg _)
  have hxm : x ≤ (m : ℝ)⁻¹ := by
    rw [← one_div, le_div_iff₀ hm', mul_comm]
    exact (lt_of_not_ge h).le
  have ht : max (1 - (m : ℝ)*x) 0 ≤ 1 :=
    max_le (sub_le_self _ (mul_nonneg hm'.le hx.1)) zero_le_one
  rw [div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (sq_nonneg _) ht).trans (pow_le_pow_left₀ hx.1 hxm 2)) hc

private theorem primeTent_sum (q : ℕ) [NeZero q] (x : ℝ) (hx : 0 ≤ x) :
    Aprof q x = ∑' m : ℕ, primeTent q m x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Aprof, primeTent]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⁻¹⌋₊)]
  · unfold Aprof primitiveTotal smoothCharacter
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmx : (m : ℝ) * x ≤ 1 := by
      rw [← le_div_iff₀ hx, one_div]
      exact (Nat.le_floor (inv_nonneg.mpr hx.le)).mp (Finset.mem_Icc.mp hm).2
    rw [primeTent, max_eq_left (sub_nonneg.mpr hmx)]
    simp only [primeCoeff, primitiveValue, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ => ?_
    field_simp <;> ring
  · intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp [primeTent, primeCoeff]
    have hn : ¬ m ≤ ⌊x⁻¹⌋₊ := fun h => hm (Finset.mem_Icc.mpr ⟨hm', h⟩)
    have hmx : 1 ≤ (m : ℝ) * x := by
      rw [← div_le_iff₀ hx, one_div]
      exact (lt_of_not_ge fun h => hn ((Nat.le_floor (inv_nonneg.mpr hx.le)).mpr h)).le
    simp [primeTent, max_eq_right (sub_nonpos.mpr hmx)]

/-- Integrate only up to the moving breakpoint. This is the elementary
cutoff calculation used also in URHO02Riesz.Spine.Tent. -/
private theorem prime_cutoff_integral (a : ℝ) (ha : 1 ≤ a) (q : ℕ) :
    (∫ t in (0:ℝ)..1, t^q * max (1 - a*t) 0) =
      1 / a^(q+1) / (((q:ℝ)+1) * ((q:ℝ)+1+1)) := by
  have hp := zero_lt_one.trans_le ha
  have hl := inv_nonneg.mpr hp.le
  have hr := inv_le_one_of_one_le₀ ha
  have hc : Continuous (fun t : ℝ => t^q * max (1 - a*t) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 a⁻¹) (hc.intervalIntegrable a⁻¹ 1)]
  have he : (∫ t in a⁻¹..(1:ℝ), t^q * max (1 - a*t) 0) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    intro t ht
    rw [Set.uIcc_of_le hr] at ht
    have hu : 1 ≤ a*t := by rw [mul_comm, ← div_le_iff₀ hp, one_div]; exact ht.1
    change t^q * max (1 - a*t) 0 = 0
    rw [max_eq_right (sub_nonpos.mpr hu), mul_zero]
  rw [he, add_zero]
  calc
    _ = ∫ t in (0:ℝ)..a⁻¹, t^q - a * t^(q+1) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hl] at ht
      have hu : a*t ≤ 1 := by rw [mul_comm, ← le_div_iff₀ hp, one_div]; exact ht.2
      change t^q * max (1 - a*t) 0 = t^q - a * t^(q+1)
      rw [max_eq_left (sub_nonneg.mpr hu), pow_succ]
      ring
    _ = _ := by
      have hq : Continuous (fun t : ℝ => t^q) := by fun_prop
      have hq' : Continuous (fun t : ℝ => a*t^(q+1)) := by fun_prop
      rw [intervalIntegral.integral_sub (hq.intervalIntegrable _ _) (hq'.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one,
        pow_succ _ (q+1), inv_pow]
      field_simp <;> ring

private theorem primeTent_moment (q : ℕ) [NeZero q] (m n : ℕ) :
    moment (primeTent q m) (2*n+1) =
      primeCoeff q m / (m : ℝ)^shift (n+1) /
        ((shift (n+1) : ℝ) * ((shift (n+1) : ℝ) + 1)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [moment, primeTent, primeCoeff]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  calc
    _ = ∫ x in (0:ℝ)..1, primeCoeff q m *
        (x^(2*n+1+2) * max (1 - (m : ℝ)*x) 0) := by
      unfold moment
      apply intervalIntegral.integral_congr
      intro x _
      change x^(2*n+1) * primeTent q m x = primeCoeff q m *
        (x^(2*n+1+2) * max (1 - (m : ℝ)*x) 0)
      rw [primeTent, pow_add x (2*n+1) 2]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, prime_cutoff_integral _ hm',
        show shift (n+1) = 2*n+1+2+1 by unfold shift; omega,
        Nat.cast_succ (2*n+1+2)]
      ring

/-- All odd moments are the even samples, with the two factors from the
linear smoothing of the prime sum. -/
theorem prime_profile (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ContinuousOn (Aprof q) (Set.Icc 0 1) ∧
      ∀ n : ℕ, let s : ℝ := shift (n+1); moment (Aprof q) (2*n+1) = primeSeries q (shift (n+1)) / (s*(s+1)) := by
  let F := fun x : ℝ => ∑' m : ℕ, primeTent q m x
  have he : Set.EqOn (Aprof q) F (Set.Icc 0 1) := fun x hx => primeTent_sum q x hx.1
  obtain ⟨hc, hm⟩ := profile_sum (primeTent q) (fun m => primeCoeff q m / (m : ℝ)^2)
    (fun m => (primeTent_cont q m).continuousOn) (primeCoeff_summable q) (primeTent_bound q)
  refine ⟨hc.congr he, fun n => ?_⟩
  have heq : moment (Aprof q) (2*n+1) = moment F (2*n+1) := by
    unfold moment
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact congrArg (fun y : ℝ => x^(2*n+1) * y) (he hx)
  change moment (Aprof q) (2*n+1) = primeSeries q (shift (n+1)) /
    ((shift (n+1) : ℝ) * ((shift (n+1) : ℝ) + 1))
  refine heq.trans ((hm (2*n+1)).tsum_eq.symm.trans ?_)
  rw [primeSeries, ← tsum_div_const]
  refine tsum_congr fun m => ?_
  rw [primeTent_moment]
  simp only [primeCoeff, Finset.sum_mul, Finset.sum_div]

#print axioms GPArithmetic.M40.BridgeDraft.prime_profile

end GPArithmetic.M40.BridgeDraft
end
