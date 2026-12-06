import Frontdoor.CubicGrowthEdge
import Frontdoor.AlphabetEdge

/-!
# A concrete real-power criterion for the interior clipping branch

The cubic ratio is at least half the square of its denominator. Thus a
polynomial lower bound and a subquadratic upper bound for the real power
force the actual integer ceiling into the two clipping thresholds.

Every bound here is pointwise and has an ordinary proof body. The eventual
dominance argument is separate. No research axiom is used.
-/

namespace NumberTheory.Frontdoor

theorem denom_sq_le_twice_ratio (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    (denom b n)^2 ≤ 2 * ratio b n := by
  let a : ℕ := b ^ (3 ^ (n + 1))
  have ha : 2 * (n + 3) ≤ a := cubic_power_linear_lower b hb n
  have ha1 : 1 ≤ a := by omega
  have hsub : a - 1 + 1 = a := Nat.sub_add_cancel ha1
  have hthree : 3 ≤ a - 1 := by omega
  have hmul : a * 3 ≤ a * (a - 1) := Nat.mul_le_mul_left a hthree
  have hsq : a * a = a * (a - 1) + a := by
    calc
      a * a = a * (a - 1 + 1) := by rw [hsub]
      _ = a * (a - 1) + a := by ring
  change (a + 1)^2 ≤ 2 * (a * (a - 1) + 1)
  nlinarith only [hmul, hsq]

theorem interior_clipping_of_power_bounds (b : ℕ) (hb : 2 ≤ b)
    (s : ℝ) (n : ℕ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (hlo : ((n : ℝ) + 3)^2 ≤ (denom b n : ℝ) ^ exponent s)
    (hhi : 8 * (denom b n : ℝ) ^ exponent s ≤ (denom b n : ℝ)^2) :
    (n + 3)^2 ≤ Nat.ceil ((denom b n : ℝ) ^ exponent s) ∧
      Nat.ceil ((denom b n : ℝ) ^ exponent s) ≤ ratio b n / 2 := by
  have hqN : 1 ≤ denom b n := denom_positive b n
  have hq : (1 : ℝ) ≤ (denom b n : ℝ) := by exact_mod_cast hqN
  have hp : (1 : ℝ) ≤ (denom b n : ℝ) ^ exponent s :=
    Real.one_le_rpow hq (exponent_nonneg s hs ht)
  have hceil : (Nat.ceil ((denom b n : ℝ) ^ exponent s) : ℝ) <
      (denom b n : ℝ) ^ exponent s + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hceil_two : (Nat.ceil ((denom b n : ℝ) ^ exponent s) : ℝ) ≤
      2 * (denom b n : ℝ) ^ exponent s := by linarith
  have hr : (denom b n : ℝ)^2 ≤ 2 * (ratio b n : ℝ) := by
    exact_mod_cast denom_sq_le_twice_ratio b hb n
  have hceil_ratio :
      2 * (Nat.ceil ((denom b n : ℝ) ^ exponent s) : ℝ) ≤ (ratio b n : ℝ) := by
    linarith only [hceil_two, hhi, hr]
  have hceil_ratioN :
      2 * Nat.ceil ((denom b n : ℝ) ^ exponent s) ≤ ratio b n := by
    exact_mod_cast hceil_ratio
  constructor
  · have hlowR : ((n : ℝ) + 3)^2 ≤
        (Nat.ceil ((denom b n : ℝ) ^ exponent s) : ℝ) :=
      hlo.trans (Nat.le_ceil _)
    exact_mod_cast hlowR
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).2
    simpa only [Nat.mul_comm] using hceil_ratioN

end NumberTheory.Frontdoor
