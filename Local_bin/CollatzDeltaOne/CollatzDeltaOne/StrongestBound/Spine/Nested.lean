import CollatzDeltaOne.StrongestBound.Spine.Windows

/-!
Scalar proof of the branch test with directed coefficients.
The gap g uses the rounded affine price at the test proportion.
N is the remaining upper cost in units of the original population.
-/
namespace CollatzDeltaOne.StrongestBound

/-- The gap at the actual proportion cannot exceed its variance price.
This form follows directly by choosing a single common penalty. -/
theorem nested_square {g V σ : ℝ} (hσ : 0 < σ) (hV : 0 ≤ V) (hg : 0 ≤ g)
    (h : ∀ l : ℝ, 0 < l → g ≤ l * σ^2 + V / (4*l)) :
    g^2 ≤ σ^2 * V := by
  have hh := dual_square_bound (pow_pos hσ 2) hV h
  have h' := (div_le_iff₀ (pow_pos hσ 2)).mp hh
  rw [max_eq_right hg, mul_comm V] at h'
  exact h'

/-- The smaller-width test needs no derivative computation. For x ≤ p
put t=p-x and expand the quadratic at p. -/
theorem reject_lower_branch {x p g a N J σ : ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hg : 0 < g) (hJ : 0 ≤ J)
    (hN : 0 < N) (hgap : σ^2 * N < g^2)
    (hslope : σ^2 * J^2 < 4 * a^2 * N)
    (hprice : x ≤ p → ∀ l : ℝ, 0 < l →
      g + a * (p-x) ≤ l * σ^2 + (N + J*(p-x)) / (4*l)) :
    p < x := by
  by_contra! h
  have ht := sub_nonneg.mpr h
  have hpos : 0 < g + a*(p-x) := add_pos_of_pos_of_nonneg hg (mul_nonneg ha.le ht)
  have hc : 0 < N + J*(p-x) := add_pos_of_pos_of_nonneg hN (mul_nonneg hJ ht)
  have hr := nested_square hσ hc.le hpos.le (hprice h)
  have hs : σ^2 * J < 2 * a * g := by
    have hu := mul_lt_mul_of_pos_left hslope (pow_pos hσ 2)
    have hv := mul_lt_mul_of_pos_left hgap (show 0 < 4 * a^2 by positivity)
    have hsq : (σ^2 * J)^2 < (2 * a * g)^2 := by
      linear_combination hu + hv
    by_contra! hle
    exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) hle 2)) hsq
  have ht' := mul_le_mul_of_nonneg_right hs.le ht
  have hsquare := sq_nonneg (a * (p-x))
  have hbad : (g + a * (p-x))^2 < (g + a * (p-x))^2 := by
    linear_combination hr + ht' + hsquare + hgap
  exact lt_irrefl _ hbad

end CollatzDeltaOne.StrongestBound
