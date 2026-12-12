import KTheta6N.Spine.KThetaNormalizerProfile
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Padics.PadicVal.Defs

/-!
# Frozen high-prime profile: exact branch reductions

These lemmas concern the concrete integer profile in FIX1.  They do not
assert any p-adic lower bound for the coefficients of `Family.F`, and do
not prove the factorial valuation formula.  In particular, knowing that
`L n p = 0` outside its support does not establish integrality of `F n` at
those primes.  That remains a separate mathematical and formal obligation.

Prepared for the external Lean 4.33.0 runner. No local Lean was executed.
-/

namespace KTheta.Normalization.Profile

open scoped BigOperators

/-- The high-prime range implies the square separation used in the
class-by-class pole calculation. Primality is not needed here. -/
theorem frozen_high_square_separation (n p : ℕ)
    (hn : 2 ≤ n) (hp : 3*n < p) : 16*n < p^2 := by
  have hpge : 3*n ≤ p := by omega
  have hmul : (3*n)*(3*n) ≤ p*p := Nat.mul_le_mul hpge hpge
  have hn2 : 2*n ≤ n*n := Nat.mul_le_mul_right n hn
  nlinarith

/-- In particular, every sum of two pole indices bounded by 8n is less
than p², so a nonzero such sum cannot be divisible by p². -/
theorem frozen_high_pole_sum_lt_square (n p a b : ℕ)
    (hn : 2 ≤ n) (hp : 3*n < p) (ha : a ≤ 8*n) (hb : b ≤ 8*n) :
    a+b < p^2 := by
  have hsep := frozen_high_square_separation n p hn hp
  omega

theorem frozen_high_square_not_dvd_pole_sum (n p a b : ℕ)
    (hn : 2 ≤ n) (hp : 3*n < p) (ha : a ≤ 8*n) (hb : b ≤ 8*n)
    (hpos : 0 < a+b) : ¬ p^2 ∣ a+b := by
  intro hdvd
  have hle : p^2 ≤ a+b := Nat.le_of_dvd hpos hdvd
  have hlt := frozen_high_pole_sum_lt_square n p a b hn hp ha hb
  omega

/-- The same size argument applies to a nonzero positive difference of two
pole indices. This is one of the two factors of a² - b². -/
theorem frozen_high_square_not_dvd_pole_sub (n p a b : ℕ)
    (hn : 2 ≤ n) (hp : 3*n < p) (ha : a ≤ 8*n) (hba : b < a) :
    ¬ p^2 ∣ a-b := by
  have hsep := frozen_high_square_separation n p hn hp
  have hpos : 0 < a-b := by omega
  have hlt : a-b < p^2 := by omega
  intro hdvd
  have hle : p^2 ≤ a-b := Nat.le_of_dvd hpos hdvd
  omega

/-- Once the normalizer threshold is reached, every prime in the high
window selects exactly `Lhigh`. The statement is valid for all naturals p;
primality is not needed for this branch reduction. -/
theorem frozen_L_high_window (n p : ℕ)
    (hn : localThreshold ≤ n) (hp : 3*n < p) (hp12 : p ≤ 12*n) :
    L n p = Lhigh n p := by
  have hthreshold : ¬ n < localThreshold := by omega
  have hsmall : ¬ 108*p ≤ n := by omega
  have hmiddle : ¬ p ≤ 3*n := by omega
  simp [L, hthreshold, hsmall, hmiddle, hp12]

/-- Beyond the full pole range, the explicit raw high-prime charge is zero.
This is only an identity about the proposed integer profile. -/
theorem frozen_highRaw_after_eight (n p : ℕ) (hp : 8*n < p) :
    highRaw n p = 0 := by
  have hfour : ¬ p ≤ 4*n := by omega
  have hsixteen : ¬ 3*p ≤ 16*n := by omega
  have height : ¬ p ≤ 8*n := by omega
  simp [highRaw, hfour, hsixteen, height]

/-- In the late high window, the proposed exponent is exactly the factorial
scale formula; its vanishing requires a separate factorial valuation proof. -/
theorem frozen_Lhigh_after_eight (n p : ℕ) (hp : 8*n < p) :
    Lhigh n p = sigma n p := by
  simp [Lhigh, frozen_highRaw_after_eight n p hp]

/-- The explicit schedule vanishes after 12n, including for early indices.
No claim about the coefficient valuation of `Family.F` follows from this
profile identity alone. -/
theorem frozen_L_outside_support (n p : ℕ) (hp : 12*n < p) :
    L n p = 0 := by
  by_cases hn : n < localThreshold
  · simp [L, hn]
  · have hsmall : ¬ 108*p ≤ n := by omega
    have hmiddle : ¬ p ≤ 3*n := by omega
    have hwindow : ¬ p ≤ 12*n := by omega
    simp [L, hn, hsmall, hmiddle, hwindow]

/-- A prime larger than a factorial's argument contributes zero to the
proposed natural-number factorial valuation. -/
theorem frozen_factorialValuation_eq_zero (p m : ℕ) (hp : p.Prime)
    (hm : m < p) : factorialValuation p m = 0 := by
  have hnot : ¬ p ∣ Nat.factorial m := by
    intro hdvd
    have hle : p ≤ m := hp.dvd_factorial.mp hdvd
    omega
  have hval : padicValNat p (Nat.factorial m) = 0 :=
    padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr hnot))
  simp [factorialValuation, hval]

/-- All factorials entering sigma have arguments below p when p > 12n.
The separate term 4 is also a p-unit in this range for n >= 1. -/
theorem frozen_sigma_after_twelve (n p : ℕ) (hn : 1 ≤ n)
    (hp : p.Prime) (hlarge : 12*n < p) : sigma n p = 0 := by
  have h8 : factorialValuation p (8*n) = 0 :=
    frozen_factorialValuation_eq_zero p (8*n) hp (by omega)
  have h1 : factorialValuation p n = 0 :=
    frozen_factorialValuation_eq_zero p n hp (by omega)
  have h4not : ¬ p ∣ 4 := by
    intro hdvd
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num : 0 < 4) hdvd
    omega
  have h4 : padicValNat p 4 = 0 :=
    padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr h4not))
  have hsum : (∑ j ∈ Finset.Ico 1 (6*n), factorialValuation p (2*j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjlt : j < 6*n := (Finset.mem_Ico.mp hj).2
    exact frozen_factorialValuation_eq_zero p (2*j) hp (by omega)
  simp [sigma, h8, h1, h4, hsum]

/-- The high exponent itself is zero beyond 12n. This still does not prove
the determinant's coefficient valuations are nonnegative there. -/
theorem frozen_Lhigh_after_twelve (n p : ℕ) (hn : 1 ≤ n)
    (hp : p.Prime) (hlarge : 12*n < p) : Lhigh n p = 0 := by
  have h8 : 8*n < p := by omega
  rw [frozen_Lhigh_after_eight n p h8]
  exact frozen_sigma_after_twelve n p hn hp hlarge

end KTheta.Normalization.Profile
