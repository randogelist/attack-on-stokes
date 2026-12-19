import OZDI_asym.DensityOne.QuantPrimeChain
import OZDI_asym.DensityOne.QuantPrimeBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative prime convolution

In the prime chain identity at p*n the divisor d = n contributes exactly
the desired prime row. All other terms involve coefficients of partial
derivatives at strictly smaller arguments. The cardinalities of both
finite sums and their scalar factors are bounded by the same C.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

private theorem norm_bounded_sum {ι : Type} (A : Finset ι) (f : ι → ℂ)
    {C y : ℝ} (hA : (A.card : ℝ) ≤ C) (hy : 0 ≤ y)
    (hf : ∀ i ∈ A, ‖f i‖ ≤ y) :
    ‖∑ i ∈ A, f i‖ ≤ C * y := by
  calc
    _ ≤ ∑ i ∈ A, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ A, y := Finset.sum_le_sum hf
    _ = (A.card : ℝ) * y := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hy

private theorem convolution_cost {C E : ℝ} (hc : 2 ≤ C) (he : 0 ≤ E) :
    C * E + C * (C * (E * (C * C))) ≤ E * C ^ 6 := by
  have hc1 : 1 ≤ C := le_trans (by norm_num : (1 : ℝ) ≤ 2) hc
  have h4 : C ≤ C ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hc1 (by decide : (1 : ℕ) ≤ 4)
  have h2 : 2 ≤ C ^ 2 := hc.trans (le_self_pow₀ hc1 (by decide : (2 : ℕ) ≠ 0))
  calc
    _ = E * (C + C ^ 4) := by ring
    _ ≤ E * (C ^ 4 + C ^ 4) :=
      mul_le_mul_of_nonneg_left (add_le_add h4 le_rfl) he
    _ = E * (2 * C ^ 4) := by ring
    _ ≤ E * (C ^ 2 * C ^ 4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) he
    _ = _ := by ring

/-- A bound for the entire prime row before applying a finite inverse. -/
theorem prime_convolution_bound {s t n : ℕ} (p : Nat.Primes) (P : Test)
    (hg : P.vars ⊆ grid t) (hn : 0 < n) (hns : p.val * n ≤ s)
    {C E : ℝ} (hc : 2 ≤ C) (hs : (s : ℝ) ≤ C) (ht : (t.factorial : ℝ) ≤ C)
    (hgrid : ((grid t).card : ℝ) ≤ C) (he : 0 ≤ E)
    (hh : ‖coefficients P (p.val * n)‖ ≤ E)
    (hprev : ∀ d < n, ∀ j ∈ grid t, ‖coefficients (MvPolynomial.pderiv j P) d‖ ≤ E) :
    ‖∑ j ∈ grid t, coefficients (MvPolynomial.pderiv j P) n * jetAF j p.val‖ ≤
      E * C ^ 6 := by
  have hc0 : 0 ≤ C := le_trans (by norm_num : (0 : ℝ) ≤ 2) hc
  let D := n.divisors.erase n
  let F (j : Index) (d : ℕ) := coefficients (MvPolynomial.pderiv j P) d *
    (((p.val * (n / d)).factorization p.val : ℂ) * jetAF j (p.val * (n / d)))
  let L := ((p.val * n).factorization p.val : ℂ) * coefficients P (p.val * n)
  let B := ∑ j ∈ grid t, ∑ d ∈ D, F j d
  have hsplit : L = B + ∑ j ∈ grid t,
      coefficients (MvPolynomial.pderiv j P) n * jetAF j p.val := by
    have h := quant_prime_chain p P hg n
    change L = ∑ j ∈ grid t, ∑ d ∈ n.divisors, F j d at h
    unfold B
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_erase_add _ (F j) (Nat.mem_divisors_self n hn.ne')]
    refine congrArg (fun z => (∑ d ∈ D, F j d) + z) ?_
    unfold F
    rw [Nat.div_self hn, mul_one, p.property.factorization_self, Nat.cast_one, one_mul]
  have hlt (d : ℕ) (hd : d ∈ D) : d < n := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
    exact lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hmem)) hne
  have hdcard : (D.card : ℝ) ≤ C := by
    have hsub : D ⊆ Finset.range n := fun d hd => Finset.mem_range.mpr (hlt d hd)
    have hdn : D.card ≤ n := (Finset.card_le_card hsub).trans (Finset.card_range n).le
    have hnp : n ≤ p.val * n := by
      simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ p.val from p.property.pos)
    exact (Nat.cast_le.mpr (hdn.trans (hnp.trans hns))).trans hs
  have hl : ‖L‖ ≤ C * E := by
    unfold L
    rw [norm_mul]
    exact mul_le_mul ((factorization_bound (p := p.val) hns).trans hs)
      hh (norm_nonneg _) hc0
  have hb : ‖B‖ ≤ C * (C * (E * (C * C))) := by
    refine norm_bounded_sum (grid t) (fun j => ∑ d ∈ D, F j d) hgrid (by positivity) ?_
    intro j hj
    refine norm_bounded_sum D (F j) hdcard (by positivity) ?_
    intro d hd
    have hsmall : p.val * (n / d) ≤ s :=
      (Nat.mul_le_mul_left p.val (Nat.div_le_self n d)).trans hns
    unfold F
    rw [norm_mul, norm_mul]
    refine mul_le_mul (hprev d (hlt d hd) j hj) ?_ (by positivity) he
    exact mul_le_mul ((factorization_bound (p := p.val) hsmall).trans hs)
      ((jet_point_bound j hj _).trans ht) (norm_nonneg _) hc0
  have heq : (∑ j ∈ grid t,
      coefficients (MvPolynomial.pderiv j P) n * jetAF j p.val) = L - B := by
    rw [hsplit, add_sub_cancel_left]
  rw [heq]
  exact (norm_sub_le L B).trans ((add_le_add hl hb).trans (convolution_cost hc he))

end Secondgen.Admission.OZDIAsym.DensityOne

end
