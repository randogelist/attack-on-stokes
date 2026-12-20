import PreLean.Spine.Admission.AHVRDifferential.Spine.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Selection of the leading jet

After normalization at the smallest odd argument and largest derivative
there, every other atom tends to zero. The real variable will be restricted to the
natural numbers in the extraction theorem.
-/

set_option autoImplicit false

namespace Secondgen.Admission.AHVRDifferential

open Filter
open scoped Topology

theorem signed_log_over_pow (m d : ℕ) (hd : 0 < d) :
    Tendsto (fun x : ℝ => (-(Real.log x : ℂ)) ^ m / (x : ℂ) ^ d) atTop (𝓝 0) := by
  have hr : Tendsto (fun x : ℝ => Real.log x ^ m / x ^ d) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (m : ℝ)
        (Nat.cast_pos.mpr hd : (0 : ℝ) < d)).tendsto_div_nhds_zero
  have hc : Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ m / (x : ℂ) ^ d) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_div,
      Complex.ofReal_pow] using (Complex.continuous_ofReal.tendsto 0).comp hr
  have h := hc.const_mul ((-1 : ℂ) ^ m)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  rw [← mul_div_assoc, ← mul_pow, neg_one_mul]

private theorem signed_log_inv :
    Tendsto (fun x : ℝ => (-(Real.log x : ℂ))⁻¹) atTop (𝓝 0) := by
  have hr : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hc : Tendsto (fun x : ℝ => (Real.log x : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto 0).comp hr
  simpa only [inv_neg, neg_zero] using hc.neg

private theorem split_atom (x y : ℂ) (hx : x ≠ 0) (m n : ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    x ^ a / y ^ m * (y ^ n / x ^ b) = y ^ n / x ^ (b - a) * (y⁻¹) ^ m := by
  have hb : x ^ b = x ^ a * x ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
  rw [hb, div_mul_div_comm, mul_left_comm (y ^ m) (x ^ a),
    mul_div_mul_left _ _ (pow_ne_zero a hx)]
  simp only [inv_pow, div_eq_mul_inv, mul_inv_rev, mul_assoc]

/-- Take the coefficient of the leading normalized atom. -/
theorem scale_atom_limit (a i : Index) (hi : a.1 < i.1 ∨ (a.1 = i.1 ∧ i.2 ≤ a.2)) :
    Tendsto (fun x : ℝ => scale a x * atom i x) atTop
      (𝓝 (if i = a then (1 : ℂ) else 0)) := by
  rcases hi with hk | ⟨hk, hm⟩
  · have he : exponent a < exponent i := by unfold exponent; omega
    have hne : i ≠ a := fun h => hk.ne (congrArg Prod.fst h.symm)
    have h := (signed_log_over_pow i.2 (exponent i - exponent a)
      (Nat.sub_pos_of_lt he)).mul (signed_log_inv.pow a.2)
    rw [zero_mul] at h
    rw [if_neg hne]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (split_atom (x : ℂ) (-(Real.log x : ℂ)) (Complex.ofReal_ne_zero.mpr hx.ne')
      a.2 i.2 he.le).symm
  · have he : exponent i = exponent a := by unfold exponent; rw [hk]
    have hzero : (0 : ℂ) ^ (a.2 - i.2) = if i = a then 1 else 0 := by
      by_cases h : i = a
      · subst i
        simp
      · have hlt : i.2 < a.2 := lt_of_le_of_ne hm (fun h₂ => h (Prod.ext hk.symm h₂))
        rw [if_neg h, zero_pow (Nat.sub_pos_of_lt hlt).ne']
    have h := signed_log_inv.pow (a.2 - i.2)
    rw [hzero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hp : (x : ℂ) ^ exponent a ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne')
    have hl : -(Real.log x : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.log_pos hx).ne')
    rw [scale, atom, he, div_mul_div_comm,
      mul_comm ((-(Real.log x : ℂ)) ^ a.2) ((x : ℂ) ^ exponent a),
      mul_div_mul_left _ _ hp, inv_pow_sub₀ hl hm, div_eq_mul_inv]
    exact mul_comm _ _

end Secondgen.Admission.AHVRDifferential
