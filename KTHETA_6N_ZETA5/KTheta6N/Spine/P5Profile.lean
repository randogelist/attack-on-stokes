import KTheta6N.Spine.P4ProfileRaw
import KTheta6N.Spine.High

/-!
Candidate steps toward `HighProfileComparison 1`. The exact sigma floor
model is still an explicit premise of `profile_lower_of_sigma_model`; no
high-profile rate or full comparison is asserted here. This file has not
been compiled or audited.
-/

namespace KTheta.Phase5.Profile

open scoped BigOperators

noncomputable section

open KTheta.Normalization.Profile
open KTheta.Phase4.Profile

/-- For high primes, the terms from `n!` and `4` in the exact factorial
formula vanish. The remaining factorial terms still require Legendre's
formula and the finite floor-count identity. -/
theorem sigma_high_reduction (n p : ℕ) (hn : 2 ≤ n)
    (hp : p.Prime) (hhigh : 3*n < p) :
    sigma n p =
      12 * (n : ℤ) * factorialValuation p (8*n) -
        2 * ∑ j ∈ Finset.Ico 1 (6*n), factorialValuation p (2*j) := by
  have h1 : factorialValuation p n = 0 :=
    frozen_factorialValuation_eq_zero p n hp (by omega)
  have h4not : ¬ p ∣ 4 := by
    intro hdiv
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num : 0 < 4) hdiv
    omega
  have h4 : padicValNat p 4 = 0 :=
    padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr h4not))
  simp only [sigma, Int.ofNat_eq_natCast, h1, h4, Nat.cast_zero,
    mul_zero, sub_zero, add_zero]

/-- The finite floor model obtained from the one-digit factorial valuation
and counting, stated separately so that its proof obligations stay visible. -/
def sigmaFloorModel (n p : ℕ) : ℤ :=
  12 * (n : ℤ) * (((8*n)/p : ℕ) : ℤ) -
    2 * (max 0 ((12*(n : ℤ) - (p : ℤ))/2) +
      max 0 ((12*(n : ℤ) - 2*(p : ℤ))/2) +
      max 0 ((12*(n : ℤ) - 3*(p : ℤ))/2))

/-- The integer continuous-floor profile before the final -1 allowance. -/
def integerScaffold (n p : ℕ) : ℤ :=
  12 * (n : ℤ) * (((8*n)/p : ℕ) : ℤ) -
    (max 0 (12*(n : ℤ) - (p : ℤ)) +
      max 0 (12*(n : ℤ) - 2*(p : ℤ)) +
      max 0 (12*(n : ℤ) - 3*(p : ℤ))) + rawIdeal n p

/-- If sigma has the exact floor model, the audited rounding gain and
raw-charge bound give the integer lower bound. The equality of the floor
model with sigma, and the match with the seven strips, remain unproved. -/
theorem profile_lower_of_sigma_model (n p : ℕ)
    (hn : localThreshold ≤ n) (hhigh : 3*n < p) (hp12 : p < 12*n)
    (hodd : (p : ℤ) % 2 = 1)
    (hsigma : sigma n p = sigmaFloorModel n p) :
    integerScaffold n p - 1 ≤ L n p := by
  have hp12z : (p : ℤ) < 12*(n : ℤ) := by exact_mod_cast hp12
  have ht : 0 < 12*(n : ℤ) - (p : ℤ) := by omega
  have ho : (12*(n : ℤ) - (p : ℤ)) % 2 = 1 := by omega
  have hr := three_clipped_rounding_gain
    (12 * (n : ℤ) * (((8*n)/p : ℕ) : ℤ))
    (12*(n : ℤ) - (p : ℤ))
    (12*(n : ℤ) - 2*(p : ℤ))
    (12*(n : ℤ) - 3*(p : ℤ)) ht ho
  have hraw := highRaw_ge_rawIdeal_sub_two n p
  rw [frozen_L_high_window n p hn hhigh (by omega), Lhigh, hsigma]
  unfold integerScaffold sigmaFloorModel
  omega

end
end KTheta.Phase5.Profile
