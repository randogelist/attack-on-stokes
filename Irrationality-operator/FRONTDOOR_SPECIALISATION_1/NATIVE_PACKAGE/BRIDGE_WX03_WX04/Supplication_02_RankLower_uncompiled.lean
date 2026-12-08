import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX03_WX04.Supplication_01_Truncation_uncompiled

/-!
WX03 supplication_02: rank lower bound and positive dimension.

The full bound at the selected truncation is exposed separately from its
linear-in-n consequence. Existing declaration types are preserved.
Prepared source; not Lean-verified.
-/

noncomputable section

open Filter
open scoped Topology

namespace NumberTheory.FrontdoorSpecialisation1

/-- The full WX02 lower bound at the actual selected truncation.
This retains the physical polynomial degree K = 7h, rather than only
the weaker lower bound expressed using the sequence index n. -/
theorem fixedPrimeRankLower_at_truncation
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) (n : ℕ) :
    W2.kappa p * ((7 * fixedPrimeTruncation P W1 W2 p n : ℕ) : ℝ) ≤
      (W2.dimension p (fixedPrimeTruncation P W1 W2 p n) : ℝ) := by
  have h0le :
      Classical.choose (W2.rank_lower p) ≤
        fixedPrimeTruncation P W1 W2 p n := by
    unfold fixedPrimeTruncation
    omega
  have hrankAll := Classical.choose_spec (W2.rank_lower p)
  exact hrankAll _ h0le

/-- The WX02 rank estimate, evaluated along the selected fixed-prime
truncation, dominates the linearly growing lower bound 7 κₚ (n+1). -/
theorem fixedPrimeRankLower
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) (n : ℕ) :
    W2.kappa p * ((7 * (n + 1) : ℕ) : ℝ) ≤
      (W2.dimension p (fixedPrimeTruncation P W1 W2 p n) : ℝ) := by
  have hnle :
      n + 1 ≤ fixedPrimeTruncation P W1 W2 p n := by
    unfold fixedPrimeTruncation
    omega
  have hscale :
      W2.kappa p * ((7 * (n + 1) : ℕ) : ℝ) ≤
        W2.kappa p *
          ((7 * fixedPrimeTruncation P W1 W2 p n : ℕ) : ℝ) := by
    apply mul_le_mul_of_nonneg_left
    · exact_mod_cast Nat.mul_le_mul_left 7 hnle
    · exact le_of_lt (W2.kappa_pos p)
  exact hscale.trans (fixedPrimeRankLower_at_truncation P W1 W2 p n)

/-- The dimensions are positive along the selected truncation. -/
theorem fixedPrimeDimension_pos
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) (n : ℕ) :
    0 < W2.dimension p (fixedPrimeTruncation P W1 W2 p n) := by
  have hscale :
      0 < W2.kappa p * ((7 * (n + 1) : ℕ) : ℝ) :=
    mul_pos (W2.kappa_pos p) (by positivity)
  have hdim := fixedPrimeRankLower P W1 W2 p n
  have hpositive :
      0 < (W2.dimension p (fixedPrimeTruncation P W1 W2 p n) : ℝ) :=
    lt_of_lt_of_le hscale hdim
  exact_mod_cast hpositive

end NumberTheory.FrontdoorSpecialisation1
