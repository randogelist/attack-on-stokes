import Solution6r

/-!
# Uniform odd-zeta irrationality on the closed interval [r+2, 6r-1]

This entry checks Theorem 8.1 of the port for the real part of Mathlib's
Riemann zeta function. It uses both ranges of the family certificate.
-/

namespace OddZeta

theorem uniform_odd_zeta_irrationality (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    ∃ s : ℕ, Odd s ∧ r + 2 ≤ s ∧ s ≤ 6 * r - 1 ∧
      Irrational ((riemannZeta (s : ℂ)).re) := by
  obtain ⟨s, hs, hI⟩ := exists_irrational_tsum_of_odd r hr h3
  simp only [Finset.mem_filter, Finset.mem_Icc] at hs
  obtain ⟨⟨hlo, hhi⟩, hodd⟩ := hs
  have hs2 : 2 ≤ s := by omega
  refine ⟨s, hodd, hlo, hhi, ?_⟩
  rw [riemannZeta_natCast_eq_zetaR hs2, Complex.ofReal_re]
  exact hI

end OddZeta

#check OddZeta.uniform_odd_zeta_irrationality
#print axioms OddZeta.exists_irrational_tsum_of_odd
#print axioms OddZeta.exists_zeta_ne_ratCast_of_odd
#print axioms OddZeta.uniform_odd_zeta_irrationality
