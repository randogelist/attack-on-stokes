import BKQR_CERTIFICATE.Spine.Strip.Core

/-!
# Positive weights and the normalization of the BKQR series

The paper indices start at one. Here `k = 0` means order three and
`m = 0` means denominator two. The normalization is independent of
which odd zeta values are irrational.
-/

noncomputable section

namespace BKQ.Certificate.Strip

private def weightTerm (m k : ℕ) : ℝ := ((m : ℝ) + 2)⁻¹ ^ oddOrder k

private theorem term_pos (m k : ℕ) : 0 < weightTerm m k := by
  unfold weightTerm
  positivity

private theorem ratio_bound (m : ℕ) :
    ((m : ℝ) + 2)⁻¹ ^ 2 ≤ (4 : ℝ)⁻¹ := by
  have hm : 0 ≤ (m : ℝ) := by positivity
  have h : (4 : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith
  rw [inv_pow]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h

private def boundary (m : ℕ) : ℝ := 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))

private theorem boundary_summable : Summable boundary := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide)
  have hs := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr h
  refine Summable.of_nonneg_of_le (fun n => by unfold boundary; positivity) ?_ hs
  intro n
  unfold boundary
  rw [Nat.cast_add, Nat.cast_one, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have hn : 0 ≤ (n : ℝ) := by positivity
  nlinarith

private def column (m : ℕ) : ℝ := (boundary m - boundary (m + 1)) * (1 / 2)

/-- Sum over all odd exponents at a fixed denominator. -/
private theorem column_sum (m : ℕ) : HasSum (weightTerm m) (column m) := by
  let r := ((m : ℝ) + 2)⁻¹
  have hr : r ^ 2 < 1 := lt_of_le_of_lt (ratio_bound m) (by norm_num)
  have hterm : weightTerm m = (fun k : ℕ => r ^ 3 * (r ^ 2) ^ k) := by
    funext k
    change r ^ oddOrder k = _
    rw [← pow_mul, ← pow_add, show oddOrder k = 3 + 2 * k by unfold oddOrder; omega]
  have heq : r ^ 3 * (1 - r ^ 2)⁻¹ = column m := by
    rw [← div_eq_mul_inv, div_eq_iff (sub_ne_zero.mpr (ne_of_gt hr))]
    simp only [column, boundary, r, Nat.cast_add, Nat.cast_one]
    field_simp <;> ring
  rw [hterm, ← heq]
  exact (hasSum_geometric_of_lt_one (sq_nonneg r) hr).mul_left (r ^ 3)

private theorem column_total : HasSum column (1 / 4 : ℝ) := by
  have hs := boundary_summable
  have ht := (summable_nat_add_iff (f := boundary) 1).mpr hs
  have heq : ((∑' m, boundary m) - ∑' m, boundary (m + 1)) * (1 / 2) = 1 / 4 := by
    rw [hs.tsum_eq_zero_add, add_sub_cancel_right]
    norm_num [boundary]
  rw [← heq]
  exact (hs.hasSum.sub ht.hasSum).mul_right (1 / 2 : ℝ)

private theorem iterated_sum :
    HasSum (fun m : ℕ => ∑' k : ℕ, weightTerm m k) (1 / 4 : ℝ) := by
  have h : (fun m : ℕ => ∑' k : ℕ, weightTerm m k) = column :=
    funext fun m => (column_sum m).tsum_eq
  rw [h]
  exact column_total

private theorem joint_summable : Summable (Function.uncurry weightTerm) := by
  have h : 0 ≤ Function.uncurry weightTerm := fun p => (term_pos p.1 p.2).le
  exact (summable_prod_of_nonneg h).mpr
    ⟨fun m => (column_sum m).summable, iterated_sum.summable⟩

private theorem row_summable (k : ℕ) : Summable (fun m : ℕ => weightTerm m k) :=
  joint_summable.prod_symm.prod_factor k

theorem weight_pos (k : ℕ) : 0 < weight k :=
  (row_summable k).tsum_pos (fun m => (term_pos m k).le) 0 (term_pos 0 k)

/-- The extra term at denominator 3 makes the comparison strict at order 7. -/
theorem two_term_lower (k : ℕ) :
    (2 : ℝ)⁻¹ ^ oddOrder k + (3 : ℝ)⁻¹ ^ oddOrder k ≤ weight k := by
  have h := (row_summable k).sum_le_tsum (Finset.range 2) (fun m _ => (term_pos m k).le)
  change _ ≤ ∑' m, weightTerm m k
  refine le_trans (le_of_eq ?_) h
  norm_num [Finset.sum_range_succ, weightTerm]
  simp only [one_div, inv_pow]

theorem weight_step (k : ℕ) : weight (k + 1) ≤ weight k / 4 := by
  change (∑' m, weightTerm m (k + 1)) ≤ (∑' m, weightTerm m k) / 4
  rw [div_eq_mul_inv, ← (row_summable k).tsum_mul_right]
  refine Summable.tsum_le_tsum ?_ (row_summable (k + 1))
    ((row_summable k).mul_right (4 : ℝ)⁻¹)
  intro m
  unfold weightTerm
  rw [show oddOrder (k + 1) = oddOrder k + 2 by unfold oddOrder; omega, pow_add]
  exact mul_le_mul_of_nonneg_left (ratio_bound m) (term_pos m k).le

/-- The two sums can be interchanged by joint summability of the positive array. -/
theorem weight_total : HasSum weight (1 / 4 : ℝ) := by
  have hs : Summable weight := joint_summable.prod_symm.prod
  have heq : (∑' k, weight k) = 1 / 4 := by
    change (∑' k : ℕ, ∑' m : ℕ, weightTerm m k) = _
    exact (Summable.tsum_comm (f := weightTerm) joint_summable).trans iterated_sum.tsum_eq
  rw [← heq]
  exact hs.hasSum

/-- The shifted real series is the actual Riemann zeta value, including its
vanishing imaginary part. -/
theorem zeta_eq_oddValue (k : ℕ) :
    riemannZeta (oddOrder k : ℂ) = (oddValue k : ℂ) := by
  let f : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ ^ oddOrder k
  have hshift : (fun m : ℕ => f (m + 1)) = (fun m : ℕ => weightTerm m k) := by
    funext m
    norm_num [f, weightTerm, add_assoc]
  have htail : HasSum (fun m : ℕ => f (m + 1)) (weight k) := by
    rw [hshift]
    exact (row_summable k).hasSum
  have hs : HasSum f (oddValue k) := by
    simpa [f, oddValue] using (HasSum.zero_add (f := f) htail)
  have hc : HasSum (fun m : ℕ => (f m : ℂ)) (oddValue k : ℂ) :=
    Complex.hasSum_ofReal.mpr hs
  have hk : 1 < oddOrder k := by unfold oddOrder; omega
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (s := (oddOrder k : ℂ)) (by simp [hk]),
    ← hc.tsum_eq]
  apply tsum_congr
  intro n
  simp [f, Complex.cpow_natCast, one_div, inv_pow]

theorem oddValue_eq_zeta (k : ℕ) :
    oddValue k = (riemannZeta (oddOrder k : ℂ)).re := by
  rw [zeta_eq_oddValue, Complex.ofReal_re]

end BKQ.Certificate.Strip

end
