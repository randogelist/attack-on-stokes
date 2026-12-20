import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Split

/-! The weighted negative part of the prefix average suffices for the
absolute convergence estimate on the negative series. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

def WeightedLower (E : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Summable (fun N : ℕ =>
    max (-prefixAverage E N) 0 / (N : ℝ) ^ ((3 : ℝ)/2 + ε))

private theorem minus_average_bound (E : ℕ → ℂ) (n : ℕ) :
    ‖prefixMinus E n‖ ≤
      2 * max (-prefixAverage E (n+1)) 0 * ((n+1 : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  have ha : 0 ≤ max (-prefixAverage E (n+1)) 0 := le_max_right _ _
  have ht : -prefixReal E (n+1) ≤
      max (-prefixAverage E (n+1)) 0 * ((n+1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ hp).mp
    rw [neg_div]
    exact le_max_left (-prefixAverage E (n+1)) 0
  rw [prefixMinus, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (mul_nonneg (mul_nonneg (by norm_num) ha) hp.le)
  rw [prefixMass]
  linarith only [ht]

private theorem weighted_shift {n r a y : ℝ} (hn : 0 < n) (hr : 0 < r)
    (h : r ≤ 2 * n) (ha : 0 ≤ a) (hy : 0 < y) :
    2 * a * r / n ^ y ≤ (2 * (2 : ℝ) ^ y) * (a / r ^ (y - 1)) := by
  have hpow := Real.rpow_le_rpow hr.le h hy.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn.le] at hpow
  rw [Real.rpow_sub_one hr.ne', div_div_eq_mul_div, ← mul_div_assoc,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hn y) (Real.rpow_pos_of_pos hr y)]
  calc
    _ ≤ 2 * a * r * ((2 : ℝ) ^ y * n ^ y) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- The shift from the cutoff N to the cell n = N-1 loses only a fixed
factor at each real exponent y greater than 5/2. -/
theorem WeightedLower.minus_abscissa {E : ℕ → ℂ} (h : WeightedLower E) :
    LSeries.abscissaOfAbsConv (prefixMinus E) ≤ ((5/2 : ℝ) : EReal) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  have hy0 : 0 < y := by linarith only [hy]
  have hu := h (y - 5/2) (sub_pos.mpr hy)
  rw [show (3 : ℝ)/2 + (y - 5/2) = y - 1 by ring] at hu
  have hs := (summable_nat_add_iff 1).mpr hu
  unfold LSeriesSummable
  refine Summable.of_norm_bounded (hs.mul_left (2 * (2 : ℝ) ^ y)) ?_
  intro n
  change ‖LSeries.term (prefixMinus E) (y : ℂ) n‖ ≤ (2 * (2 : ℝ) ^ y) *
    (max (-prefixAverage E (n+1)) 0 / ((n+1 : ℕ) : ℝ) ^ (y - 1))
  have ha : 0 ≤ max (-prefixAverage E (n+1)) 0 := le_max_right _ _
  have hr : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  rw [LSeries.norm_term_eq, Complex.ofReal_re]
  by_cases hz : n = 0
  · rw [if_pos hz]
    exact mul_nonneg (by positivity) (div_nonneg ha (Real.rpow_nonneg hr.le _))
  rw [if_neg hz]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hshift : ((n+1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hn1]
  exact (div_le_div_of_nonneg_right (minus_average_bound E n)
    (Real.rpow_nonneg hn.le y)).trans (weighted_shift hn hr hshift ha hy0)

#print axioms WeightedLower.minus_abscissa

#print axioms minus_average_bound
#print axioms weighted_shift

end Secondgen.Admission.OddURH.WX06

end
