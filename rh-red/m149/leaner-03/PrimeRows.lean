import TBase
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace M149.Anchored
open MeasureTheory Real GPArithmetic.M40.RR Set DirichletCharacter
open scoped Classical

-- Cutoff integral adapted from URHO02Riesz.Spine.Tent, source 77cd6cc79.
theorem cutoff_integral (a : ℝ) (ha : 1 ≤ a) (q : ℕ) :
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

def tent (a : ℝ) (x : ℝ) := x^2 * max (1 - a*x) 0

def sN (n : ℕ) := (n : ℝ)+3

theorem tent_test {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    test (tent a) n (1/a^(n+3)/(sN n*(sN n+1))) := by
  refine ⟨by unfold tent; fun_prop, ?_⟩
  simp only [moment,tent,← mul_assoc,← pow_add,cutoff_integral a ha]
  simp only [sN,Nat.cast_add,Nat.cast_ofNat]
  ring

variable {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)

def coeff (j : ℕ) := (χ (j : ZMod m)).re * ArithmeticFunction.vonMangoldt j
def slope (s : ℝ) := (deriv (LFunction χ) (s : ℂ) / LFunction χ (s : ℂ)).re

theorem slope_series (n : ℕ) :
    HasSum (fun j => coeff χ j / (j:ℝ)^(n+3)) (-slope χ (sN n)) := by
  have hs : 1 < (sN n : ℂ).re := by simp [sN]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := LSeriesSummable_twist_vonMangoldt χ hs
  unfold LSeriesSummable at h
  rw [slope,deriv_LFunction_eq_deriv_LSeries _ hs, LFunction_eq_LSeries _ hs, ← Complex.neg_re,
    ← neg_div, ← LSeries_twist_vonMangoldt_eq _ hs]
  refine (Complex.hasSum_re h.hasSum).congr_fun fun j => ?_
  rcases eq_or_ne j 0 with rfl | hj
  · simp [coeff]
  rw [LSeries.term_of_ne_zero hj, show (sN n : ℂ) = ((n+3:ℕ) : ℂ) by simp [sN], Complex.cpow_natCast]
  change _ = (χ (j : ZMod m) * (ArithmeticFunction.vonMangoldt j : ℂ) / (j : ℂ)^(n+3)).re
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rfl

theorem tent_bound (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖coeff χ j * tent j x‖ ≤ ‖coeff χ j / (j:ℝ)^2‖ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [coeff]
  have hp : (0:ℝ) < j := by positivity
  rw [norm_mul, norm_div, Real.norm_eq_abs ((j:ℝ)^2), abs_of_nonneg (sq_nonneg _),
      div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tent j x by unfold tent; positivity)]
  unfold tent
  by_cases h : 1 ≤ (j:ℝ)*x
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]; positivity
  have ht : x ≤ (j:ℝ)⁻¹ := by rw [← one_div,le_div_iff₀ hp,mul_comm]; exact (lt_of_not_ge h).le
  rw [← inv_pow]
  exact (mul_le_of_le_one_right (sq_nonneg _) (max_le (sub_le_self _ (by positivity)) zero_le_one)).trans
    (pow_le_pow_left₀ hx ht 2)

theorem row_smooth (x : ℝ) (hx : x ∈ unitI) :
    row (smoothCharacter χ) x = ∑' j : ℕ, coeff χ j * tent j x := by
  rcases hx.1.eq_or_lt with he|hp
  · subst x; simp [row,tent]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⁻¹⌋₊)]
  · unfold row smoothCharacter
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have ht := Nat.le_floor_iff (inv_nonneg.mpr hp.le) |>.mp (Finset.mem_Icc.mp hj).2
    rw [← one_div,le_div_iff₀ hp] at ht
    rw [tent,max_eq_left (sub_nonneg.mpr ht),coeff]
    field_simp
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp [coeff]
    have hl : x⁻¹ < (j:ℝ) := lt_of_not_ge fun he =>
      hj (Finset.mem_Icc.mpr ⟨h,Nat.le_floor he⟩)
    rw [← one_div, div_lt_iff₀ hp] at hl
    simp [tent,max_eq_right (sub_nonpos.mpr hl.le)]

theorem smooth_test (n : ℕ) :
    test (row (smoothCharacter χ)) n (-slope χ (sN n) / (sN n*(sN n+1))) := by
  let v (j : ℕ) := coeff χ j / (j:ℝ)^(n+3) / (sN n*(sN n+1))
  have h (j : ℕ) : test (fun x => coeff χ j * tent j x) n (v j) := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · simp [test,v,coeff,moment,continuousOn_const]
    apply ((tent_test (a := (j:ℝ)) (by exact_mod_cast hj) n).scale (coeff χ j)).change
    · exact fun _ _ => rfl
    · unfold v; ring
  exact (test.series h (slope_expansion χ).summable.norm (fun j _ hx => tent_bound χ j hx.1)
    ((slope_series χ n).div_const _)).change (row_smooth χ) rfl

variable (q : ℕ) [NeZero q]
def totalSlope (s : ℝ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q, @slope χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s

theorem prime_test (n : ℕ) :
    test (row (primitiveTotal q)) n (-totalSlope q (sN n) / (sN n*(sN n+1))) := by
  apply (test.fin (fun χ : DirichletCharacter ℂ q => @smooth_test χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter n)).change
  · intro x _
    simp only [row,primitiveTotal,Finset.mul_sum]
  · simp only [totalSlope,← Finset.sum_div,Finset.sum_neg_distrib]

#print axioms prime_test
end M149.Anchored
end
