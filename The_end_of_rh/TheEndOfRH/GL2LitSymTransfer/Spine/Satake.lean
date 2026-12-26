import TheEndOfRH.GL2LitSymTransfer.Spine.TraceRadius

/-!
For a pair with unitary determinant and conjugate-dual trace,
the scalar height recovers the actual maximal real exponent.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open scoped ComplexConjugate

private theorem radius_of_ordered_pair {z : ℂ} {x y : ℝ} (hy : 0 < y)
    (hle : x ≤ y) (hmul : x * y = 1) (hs : ‖z‖ = x + y) :
    traceRadius z = y := by
  have hge : 1 ≤ y := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right hle hy.le
    have ht := mul_lt_mul_of_pos_left h hy
    linarith only [hmul, hh, ht, h]
  have he : x = 1 / y := (eq_div_iff hy.ne').mpr hmul
  apply traceRadius_unique hge
  rw [hs, he, add_comm]

variable {α β : ℂ}

/-- The two scalar hypotheses force either unit moduli or equality
in the triangle inequality. No distinct-root condition occurs. -/
theorem traceRadius_satake (hdet : ‖α * β‖ = 1)
    (htrace : conj (α + β) = α⁻¹ + β⁻¹) :
    traceRadius (α + β) = max ‖α‖ ‖β‖ := by
  have hab : α * β ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdet
    exact zero_ne_one hdet
  have ha := left_ne_zero_of_mul hab
  have hb := right_ne_zero_of_mul hab
  have hmul : ‖α‖ * ‖β‖ = 1 := (norm_mul α β).symm.trans hdet
  have hprod : conj α * conj β = α⁻¹ * β⁻¹ := by
    rw [← map_mul, ← mul_inv]
    apply mul_left_cancel₀ hab
    rw [mul_inv_cancel₀ hab, Complex.mul_conj, ← Complex.sq_norm,
      hdet, one_pow, Complex.ofReal_one]
  rw [map_add] at htrace
  have hroot : (conj α - α⁻¹) * (conj α - β⁻¹) = 0 := by
    linear_combination (conj α) * htrace - hprod
  rcases mul_eq_zero.mp hroot with h | h
  · have hs : ‖α‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.sq_norm, ← Complex.mul_conj, sub_eq_zero.mp h,
        mul_inv_cancel₀ ha, Complex.ofReal_one]
    have hα : ‖α‖ = 1 := by
      calc
        ‖α‖ = Real.sqrt (‖α‖ ^ 2) := (Real.sqrt_sq (norm_nonneg α)).symm
        _ = 1 := by rw [hs, Real.sqrt_one]
    have hβ : ‖β‖ = 1 := by simpa only [hα, one_mul] using hmul
    rw [hα, hβ, max_self, traceRadius_eq_one_iff]
    exact (norm_add_le α β).trans (by rw [hα, hβ]; norm_num)
  · have hscale : ((‖α‖ ^ 2 : ℝ) : ℂ) * β = α := by
      rw [Complex.sq_norm, ← Complex.mul_conj, sub_eq_zero.mp h, mul_assoc,
        inv_mul_cancel₀ hb, mul_one]
    have he : α + β = ((‖α‖ ^ 2 + 1 : ℝ) : ℂ) * β := by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_mul, hscale, one_mul]
    have hs : ‖α + β‖ = ‖α‖ + ‖β‖ := by
      rw [he, norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ ‖α‖ ^ 2 + 1),
        add_mul, one_mul, pow_two, mul_assoc, hmul, mul_one]
    rcases le_total ‖α‖ ‖β‖ with hle | hle
    · rw [max_eq_right hle]
      exact radius_of_ordered_pair (norm_pos_iff.mpr hb) hle hmul hs
    · rw [max_eq_left hle]
      exact radius_of_ordered_pair (norm_pos_iff.mpr ha) hle
        ((mul_comm _ _).trans hmul) (hs.trans (add_comm _ _))

theorem traceHeight_satake {q : ℕ} (hq : 2 ≤ q) (hdet : ‖α * β‖ = 1)
    (htrace : conj (α + β) = α⁻¹ + β⁻¹) :
    traceHeight q (α + β) =
      max (Real.log ‖α‖ / Real.log (q : ℝ)) (Real.log ‖β‖ / Real.log (q : ℝ)) := by
  have hab : α * β ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdet
    exact zero_ne_one hdet
  have ha := norm_pos_iff.mpr (left_ne_zero_of_mul hab)
  have hb := norm_pos_iff.mpr (right_ne_zero_of_mul hab)
  have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  have hl := (Real.log_pos hq').le
  rw [traceHeight, traceRadius_satake hdet htrace]
  rcases le_total ‖α‖ ‖β‖ with hle | hle
  · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right (Real.log_le_log ha hle) hl)]
  · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right (Real.log_le_log hb hle) hl)]

end R07GL2.LitSym
end
