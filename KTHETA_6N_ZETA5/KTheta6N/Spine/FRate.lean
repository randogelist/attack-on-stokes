import KTheta6N.Spine.P7Rates

/-!
Candidate arithmetic support for the actual middle-prime rate. The uniform
bound below is intentionally coarse: it does not establish the deficit
Riemann sum, the sharp limiting rate, or the checker-to-mathematics bridge.
No local Lean compilation or theorem-level audit has been performed.
-/

namespace KTheta.Frontier.Rate

open Finset
open scoped BigOperators
open KTheta.Normalization.Profile

noncomputable section

/-- Uniform quotient bounds in the actual middle-prime band. -/
theorem middle_quotient_bounds (n p : ℕ) (hp : 0 < p)
    (hband : n < 108*p) :
    n / p ≤ 107 ∧ (8*n)/p ≤ 863 ∧ (12*n)/p ≤ 1295 := by
  have h1 : n / p < 108 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  have h8 : (8*n)/p < 864 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  have h12 : (12*n)/p < 1296 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  omega

/-- The exact factorial contribution sigma is uniformly O(n) for all
sufficiently large n in the actual middle band. The proof explicitly retains
the negative contribution -60*n*floor(n/p). This coarse bound alone does
not imply the required sharp middle-prime rate. -/
theorem sigma_middle_linear_bound (n p : ℕ)
    (hn : localThreshold ≤ n) (hp : p.Prime) (hband : n < 108*p) :
    -(32316 : ℤ)*(n : ℤ) ≤ sigma n p ∧
      sigma n p ≤ (32316 : ℤ)*(n : ℤ) := by
  have hp0 : 0 < p := hp.pos
  obtain ⟨h1,h8,h12⟩ := middle_quotient_bounds n p hp0 hband
  have h1z : (((n/p : ℕ) : ℤ)) ≤ 107 := by exact_mod_cast h1
  have h8z : ((((8*n)/p : ℕ) : ℤ)) ≤ 863 := by exact_mod_cast h8
  have h12z : ((((12*n)/p : ℕ) : ℤ)) ≤ 1295 := by exact_mod_cast h12
  have hcard : (Ico 1 (6*n)).card ≤ 6*n := by
    calc
      _ ≤ (range (6*n)).card := by
        apply Finset.card_le_card
        intro j hj
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      _ = _ := Finset.card_range _
  have hcardz : (((Ico 1 (6*n)).card : ℕ) : ℤ) ≤ (6*n : ℕ) := by
    exact_mod_cast hcard
  have hsum0 : 0 ≤ ∑ j ∈ Ico 1 (6*n), (((2*j)/p : ℕ) : ℤ) := by
    apply Finset.sum_nonneg
    intro j hj
    positivity
  have hsum : (∑ j ∈ Ico 1 (6*n), (((2*j)/p : ℕ) : ℤ)) ≤
      (6*n : ℤ)*1295 := by
    calc
      _ ≤ ∑ _j ∈ Ico 1 (6*n), (1295 : ℤ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjle : 2*j ≤ 12*n := by have := (Finset.mem_Ico.mp hj).2; omega
        have hq : (2*j)/p ≤ (12*n)/p := Nat.div_le_div_right hjle
        have hqz : (((2*j)/p : ℕ) : ℤ) ≤ (((12*n)/p : ℕ) : ℤ) := by
          exact_mod_cast hq
        omega
      _ = (((Ico 1 (6*n)).card : ℕ) : ℤ) * 1295 := by simp
      _ ≤ (6*n : ℤ)*1295 := by push_cast at *; nlinarith
  have h8prod := mul_le_mul_of_nonneg_left h8z (show 0 ≤ 12*(n : ℤ) by positivity)
  have h1prod := mul_le_mul_of_nonneg_left h1z (show 0 ≤ 60*(n : ℤ) by positivity)
  have hsigma := KTheta.Phase7.Rates.sigma_middle_quotient_sum n p hn hp hband
  have h8nonneg : 0 ≤ (12 : ℤ)*(n : ℤ)*(((8*n)/p : ℕ) : ℤ) := by positivity
  have h1nonneg : 0 ≤ (60 : ℤ)*(n : ℤ)*((n/p : ℕ) : ℤ) := by positivity
  constructor <;> nlinarith

end
end KTheta.Frontier.Rate
