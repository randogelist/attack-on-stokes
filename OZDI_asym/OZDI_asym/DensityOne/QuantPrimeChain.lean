import OZDI_asym.DensityOne.QLeibniz

/-! The divisor recurrence and the support and degree of its partial derivatives. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open MvPolynomial

/-- Exact triangular recurrence. The term d = n reads the prime
coefficient of each coordinate, and the proper divisors enter at d < n. -/
theorem quant_prime_chain {t : ℕ} (p : Nat.Primes) (P : Test) (hg : P.vars ⊆ grid t)
    (n : ℕ) :
    ((p.val * n).factorization p.val : ℂ) * coefficients P (p.val * n) =
      ∑ j ∈ grid t, ∑ d ∈ n.divisors, coefficients (MvPolynomial.pderiv j P) d *
        (((p.val * (n / d)).factorization p.val : ℂ) * jetAF j (p.val * (n / d))) := by
  rw [jet_prime_chain p t P hg n]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b => coefficients (pderiv j P) a * primeShift p (jetAF j) b] <;>
    simp only [primeShift_apply]

private theorem partial_preimage {P : Test} {j : Index} {m : Index →₀ ℕ}
    (hm : m ∈ (pderiv j P).support) : m + Finsupp.single j 1 ∈ P.support := by
  apply mem_support_iff.mpr
  intro hz
  apply mem_support_iff.mp hm
  rw [coeff_pderiv, hz, zero_mul]

/-- Every partial stays inside the original square of labels. -/
theorem quant_partial_vars (P : Test) (j : Index) :
    (MvPolynomial.pderiv j P).vars ⊆ P.vars := by
  intro i hi
  obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support i).mp hi
  refine support_subset_vars_of_mem_support (partial_preimage hm) ?_
  have hne := Finsupp.mem_support_iff.mp him
  rw [Finsupp.mem_support_iff, Finsupp.add_apply]
  omega

/-- One partial derivative spends one unit of the degree bound. -/
theorem quant_partial_degree {d : ℕ} (P : Test) (j : Index)
    (hd : P.totalDegree ≤ d + 1) : (MvPolynomial.pderiv j P).totalDegree ≤ d := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro m hm
  have h := (le_totalDegree (partial_preimage hm)).trans hd
  rw [Finsupp.sum_add_index' (h := fun (_ : Index) (e : ℕ) => e)
        (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (h := fun (_ : Index) (e : ℕ) => e) rfl] at h
  exact Nat.le_of_succ_le_succ h

end Secondgen.Admission.OZDIAsym.DensityOne

end
