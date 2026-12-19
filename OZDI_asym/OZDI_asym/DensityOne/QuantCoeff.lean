import OZDI_asym.DensityOne.MonoDegree
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Norm

/-!
# Coefficient bounds from ordinary partial derivatives

A partial derivative recovers each nonconstant coefficient with an integer
factor of modulus at least one. The Dirichlet coefficient at one evaluates
the whole polynomial at the first jet vector, so it bounds the remaining
constant coefficient after subtracting the nonconstant terms.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

/-- The integer monomial with exponent e has the same support after lifting.
This lets the box construction apply to complex coefficient polynomials. -/
theorem quant_support_subset_colExps {P : Test} {t : ℕ}
    (hg : P.vars ⊆ grid t) (ht : P.totalDegree ≤ t) : P.support ⊆ colExps t := by
  intro e he
  let Q : IntTest := MvPolynomial.monomial e 1
  have hd : Q.totalDegree ≤ t :=
    (MvPolynomial.totalDegree_monomial_le e (1 : ℤ)).trans
      ((MvPolynomial.le_totalDegree he).trans ht)
  have hv : ∀ i ∈ Q.vars, i.1 ≤ t ∧ i.2 ≤ t := by
    intro i hi
    have hQ : Q.vars = e.support :=
      MvPolynomial.vars_monomial (s := e) (one_ne_zero : (1 : ℤ) ≠ 0)
    rw [hQ] at hi
    have h := hg (MvPolynomial.support_subset_vars_of_mem_support he hi)
    rw [grid] at h
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp h
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hl),
      Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩
  refine support_liftTest_subset_colExps hd hv ?_
  apply MvPolynomial.mem_support_iff.mpr
  simp [liftTest, Q, MvPolynomial.map_monomial, MvPolynomial.coeff_monomial]

private theorem nonconstant_coeff_bound {t : ℕ} (P : Test) (hg : P.vars ⊆ grid t)
    {C : ℝ} (hc : 0 ≤ C)
    (hp : ∀ i ∈ grid t, ∀ e, ‖(MvPolynomial.pderiv i P).coeff e‖ ≤ C)
    (e : Index →₀ ℕ) (hne : e ≠ 0) : ‖P.coeff e‖ ≤ C := by
  by_cases he : e ∈ P.support
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hi' := hg (MvPolynomial.support_subset_vars_of_mem_support he hi)
    have h := hp i hi' (e - Finsupp.single i 1)
    rw [MvPolynomial.coeff_pderiv,
      Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi), norm_mul] at h
    refine le_trans (le_mul_of_one_le_right (norm_nonneg _) ?_) h
    rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]
    exact Nat.one_le_cast.mpr (Nat.succ_pos _)
  · rw [MvPolynomial.notMem_support_iff.mp he, norm_zero]
    exact hc

private theorem constant_coeff_bound {t : ℕ} (P : Test)
    (hs : P.support ⊆ colExps t) {C : ℝ} (hc : 0 ≤ C) (hh : ‖coefficients P 1‖ ≤ C)
    (hn : ∀ e, e ≠ 0 → ‖P.coeff e‖ ≤ C)
    (h1 : ∀ j ∈ monoCols t, ‖coefficients (monoBasis j) 1‖ ≤ 1) :
    ‖P.coeff 0‖ ≤ (1 + ((monoCols t).card : ℝ)) * C := by
  by_cases hzero : (0 : Index →₀ ℕ) ∈ P.support
  · let f (e : Index →₀ ℕ) := P.coeff e * coefficients (colTest e) 1
    let E := (colExps t).erase 0
    have hconst : coefficients (colTest 0) 1 = 1 := by
      change coefficients 1 1 = 1
      simp [coefficients]
    have heq : P.coeff 0 = coefficients P 1 - ∑ e ∈ E, f e := by
      apply eq_sub_iff_add_eq.mpr
      have h := Finset.add_sum_erase (colExps t) f (hs hzero)
      rw [show f 0 = P.coeff 0 by unfold f; rw [hconst, mul_one]] at h
      exact h.trans (coefficients_colExps hs 0).symm
    have hcard : E.card ≤ (monoCols t).card := by
      have hi : Function.Injective (Encodable.encode : (Index →₀ ℕ) → ℕ) :=
        Encodable.encode_injective
      rw [monoCols, Finset.card_image_of_injective _ hi]
      exact Finset.card_erase_le
    have hsum : ‖∑ e ∈ E, f e‖ ≤ ((monoCols t).card : ℝ) * C := by
      calc
        _ ≤ ∑ e ∈ E, ‖f e‖ := norm_sum_le _ _
        _ ≤ ∑ _e ∈ E, C := by
          refine Finset.sum_le_sum ?_
          intro e he
          obtain ⟨hne, he'⟩ := Finset.mem_erase.mp he
          have hj : Encodable.encode e ∈ monoCols t :=
            Finset.mem_image.mpr ⟨e, he', rfl⟩
          have hb := h1 _ hj
          rw [monoBasis, monoExp_encode] at hb
          unfold f
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (hn e hne)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hc
    rw [heq, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add hh hsum)
  · rw [MvPolynomial.notMem_support_iff.mp hzero, norm_zero]
    exact mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) hc

theorem coeff_from_partials {t : ℕ} (P : Test) (hg : P.vars ⊆ grid t)
    {C : ℝ} (hc : 0 ≤ C) (hh : ‖coefficients P 1‖ ≤ C)
    (hp : ∀ i ∈ grid t, ∀ e, ‖(MvPolynomial.pderiv i P).coeff e‖ ≤ C)
    (ht : P.totalDegree ≤ t)
    (h1 : ∀ j ∈ monoCols t, ‖coefficients (monoBasis j) 1‖ ≤ 1) :
    ∀ e, ‖P.coeff e‖ ≤ (1 + ((monoCols t).card : ℝ)) * C := by
  have hn := nonconstant_coeff_bound P hg hc hp
  intro e
  by_cases he : e = 0
  · subst e
    exact constant_coeff_bound P (quant_support_subset_colExps hg ht) hc hh hn h1
  · exact (hn e he).trans (le_mul_of_one_le_left hc (le_add_of_nonneg_right
      (Nat.cast_nonneg _)))

end Secondgen.Admission.OZDIAsym.DensityOne

end
