import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CX_PNT_Q_FOURTH.Spine.Principal

/-!
# The one-sided fourth-power prime product implies ordinary RH

The arithmetic estimate is a hypothesis. C(N) is a natural number
formed from ordinary primes, with no character or field parameters.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth

open Filter SplitPNT

def primeProduct (N : ℕ) : ℕ :=
  ∏ p ∈ Finset.range N, if p.Prime then p ^ (N-p) else 1

/-- At every exponent just above a half, lower-bound log C(N)/N
on a tail of integer fourth powers. The constants may vary with a. -/
def CX_PNT_Q_FOURTH : Prop :=
  ∀ a : ℝ, 1/2 < a → a < 1 →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m : ℕ in atTop,
      ((m^4 : ℕ) : ℝ) / 2 - B * ((m^4 : ℕ) : ℝ)^a ≤
        Real.log (primeProduct (m^4) : ℝ) / ((m^4 : ℕ) : ℝ)

theorem log_product_riesz (N : ℕ) :
    Real.log (primeProduct N : ℝ) / (N : ℝ) = riesz primeWeight N := by
  have hne (p : ℕ) (_ : p ∈ Finset.range N) :
      ((if p.Prime then p ^ (N-p) else 1 : ℕ) : ℝ) ≠ 0 := by
    split_ifs with hp
    · exact_mod_cast pow_ne_zero (N-p) hp.ne_zero
    · simp
  rw [primeProduct, Nat.cast_prod, Real.log_prod hne, Finset.sum_div, riesz]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hlt : p < N := Finset.mem_range.mp hp
  have hn : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le p) hlt))
  by_cases h : p.Prime
  · rw [if_pos h, Nat.cast_pow, Real.log_pow, Nat.cast_sub hlt.le, primeWeight, if_pos h]
    field_simp [hn] <;> ring
  · simp [primeWeight, h]

theorem fourth_of_product (h : CX_PNT_Q_FOURTH) (a : ℝ)
    (ha : 1/2 < a) (ha1 : a < 1) : FourthPrimeAt a := by
  obtain ⟨B, hB, hlow⟩ := h a ha ha1
  refine ⟨B, hB, ?_⟩
  filter_upwards [hlow] with m hm
  rw [log_product_riesz] at hm
  exact hm

theorem riemannHypothesis_of_CX_PNT_Q_FOURTH (h : CX_PNT_Q_FOURTH) :
    _root_.RiemannHypothesis :=
  rh_of_fourth_means (fourth_of_product h)

#print primeProduct
#print CX_PNT_Q_FOURTH
#check log_product_riesz
#check fourth_of_product
#check principalPolar
#check weight_le
#check principal_riesz_bound
#check principal_fourth_mean
#check xi_nonzero
#check rh_of_fourth_means
#check riemannHypothesis_of_CX_PNT_Q_FOURTH
#print axioms log_product_riesz
#print axioms fourth_of_product
#print axioms principalPolar
#print axioms weight_le
#print axioms principal_riesz_bound
#print axioms principal_fourth_mean
#print axioms xi_nonzero
#print axioms rh_of_fourth_means
#print axioms riemannHypothesis_of_CX_PNT_Q_FOURTH

end Secondgen.Admission.OddURH.PrincipalFourth

end
