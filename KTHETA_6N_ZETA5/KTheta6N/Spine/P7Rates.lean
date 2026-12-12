import KTheta6N.Spine.P6Rates
import KTheta6N.Spine.P6Profile
import KTheta6N.Spine.Middle

/-!
Candidate arithmetic reductions for the middle-prime rate. The exact
factorial and middle-level formulas below do not establish the finite
class-count comparison or the weighted prime-profile limit. No Lean compiler
has checked these declarations.
-/

namespace KTheta.Phase7.Rates

open scoped BigOperators
open KTheta.Normalization.Profile

noncomputable section

/-- In the middle-prime range all factorial valuations in sigma have one
base-p digit. The prime-counting and deficit estimates are separate. -/
theorem sigma_middle_quotient_sum (n p : ℕ)
    (hn : localThreshold ≤ n) (hp : p.Prime) (hsmall : n < 108*p) :
    sigma n p =
      12 * (n : ℤ) * (((8*n)/p : ℕ) : ℤ) -
      60 * (n : ℤ) * ((n/p : ℕ) : ℤ) -
      2 * ∑ j ∈ Finset.Ico 1 (6*n), (((2*j)/p : ℕ) : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hsizes := CustomMiddle.middle_size_conditions n p hn hsmall
  have h4not : ¬ p ∣ 4 := by
    intro hd
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num : 0 < 4) hd
    omega
  have h4 : padicValNat p 4 = 0 :=
    padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr h4not))
  have h8 : factorialValuation p (8*n) = (((8*n)/p : ℕ) : ℤ) := by
    unfold factorialValuation
    exact congrArg Int.ofNat (Phase6.Profile.factorial_one_digit p (8*n) (by omega))
  have h1 : factorialValuation p n = ((n/p : ℕ) : ℤ) := by
    unfold factorialValuation
    exact congrArg Int.ofNat (Phase6.Profile.factorial_one_digit p n (by omega))
  have hs : (∑ j ∈ Finset.Ico 1 (6*n), factorialValuation p (2*j)) =
      ∑ j ∈ Finset.Ico 1 (6*n), (((2*j)/p : ℕ) : ℤ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_Ico.mp hj).2
    unfold factorialValuation
    exact congrArg Int.ofNat (Phase6.Profile.factorial_one_digit p (2*j) (by omega))
  simp only [sigma, Int.ofNat_eq_natCast, h4, Nat.cast_zero, mul_zero,
    add_zero, h8, h1, hs]

/-- The shift-one middle level has a uniform upper bound on the actual
middle range. This does not bound the class-count contribution to the
offset. -/
theorem middleLevel_le (n p : ℕ) (hp : 0 < p) (hsmall : n < 108*p) :
    middleLevel n p ≤ 1942 := by
  have hdiv : (18*n)/p < 1944 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  have hnat : (18*n)/p ≤ 1943 := by omega
  have hcast : Int.ofNat ((18*n)/p) ≤ (1943 : ℤ) := by
    simpa only [Int.ofNat_eq_natCast, Nat.cast_ofNat] using (Int.ofNat_le.mpr hnat)
  simp only [middleLevel, Int.ofNat_eq_natCast] at *
  omega

end
end KTheta.Phase7.Rates
