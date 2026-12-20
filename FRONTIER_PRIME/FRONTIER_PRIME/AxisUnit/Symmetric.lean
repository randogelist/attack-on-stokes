import FRONTIER_PRIME.AxisUnit.Defs

/-! Recover the Poisson sum from a symmetric difference of reciprocals. -/

set_option autoImplicit false

namespace FrontierPrime.AU

private theorem poisson_reciprocal (j : ℕ) (z : ℂ) :
    ((2 * (j : ℂ) - z)⁻¹).re = UC.poisson j z := by
  have he : 2 * (j : ℂ) = ((2 * (j : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  rw [he, Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_mul_neg, UC.poisson,
    pow_two, pow_two]

/-- Every real summand is nonnegative in the open critical strip. Hence
summability of the paired terms gives summability of each half separately.
Reflection permutes the multiplicity indices, so the two sums agree. -/
theorem poisson_of_difference {m n : ℕ}
    {F : TheEndOfRH.DedekindContinuation (ES.KField m n)}
    {j : ℕ} (hj : 1 ≤ j) (τ : UC.ZeroIndex F ≃ UC.ZeroIndex F)
    (ht : ∀ i, UC.zeroValue F (τ i) = 1 - UC.zeroValue F i)
    {L : ℂ} (h : HasSum (fun i : UC.ZeroIndex F =>
      (2 * (j : ℂ) - UC.zeroValue F i)⁻¹ -
        (1 - 2 * (j : ℂ) - UC.zeroValue F i)⁻¹) (L + L)) :
    HasSum (fun i : UC.ZeroIndex F => UC.poisson j (UC.zeroValue F i)) L.re := by
  let f : UC.ZeroIndex F → ℝ := fun i => UC.poisson j (UC.zeroValue F i)
  have hnonneg (i : UC.ZeroIndex F) : 0 ≤ f i := by
    have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hz : (UC.zeroValue F i).re < 1 := i.1.property.1.2
    unfold f UC.poisson
    exact div_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hpair : HasSum (fun i => f i + f (τ i)) (L.re + L.re) := by
    have hr := Complex.hasSum_re h
    rw [Complex.add_re] at hr
    refine hr.congr_fun ?_
    intro i
    have he : 1 - 2 * (j : ℂ) - UC.zeroValue F i =
        -(2 * (j : ℂ) - UC.zeroValue F (τ i)) := by
      rw [ht]
      ring
    rw [he, inv_neg, sub_neg_eq_add, Complex.add_re, poisson_reciprocal,
      poisson_reciprocal]
  have hf : Summable f := Summable.of_nonneg_of_le hnonneg
    (fun i => le_add_of_nonneg_right (hnonneg (τ i))) hpair.summable
  have hperm : HasSum (f ∘ τ) (∑' i, f i) := τ.hasSum_iff.mpr hf.hasSum
  have he : (∑' i, f i) + (∑' i, f i) = L.re + L.re :=
    (hf.hasSum.add hperm).unique hpair
  have he' : (∑' i, f i) = L.re := by linarith only [he]
  rw [← he']
  exact hf.hasSum

end FrontierPrime.AU
