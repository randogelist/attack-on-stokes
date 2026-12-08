import FRONTDOOR_SPECIALISATION_1.WX_FIXED_PRIME_SCALING.Input_uncompiled
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
WX03 derived bridge.

This module constructs the fixed-prime truncation required by
WX_FIXED_PRIME_SCALING directly from the quantitative rank_lower field of
WX02. It introduces no research axiom and does not construct an inhabitant
of WX02. It is intentionally named _uncompiled until an explicitly assigned
native worker checks this exact source and target.
-/

noncomputable section

open Filter
open scoped Topology

namespace NumberTheory.FrontdoorSpecialisation1

/-- Choose truncation index h₀(p) + n + 2 from the WX02 threshold.
The actual paper truncation is K = 7 * fixedPrimeTruncation. -/
noncomputable def fixedPrimeTruncation
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) (n : ℕ) : ℕ :=
  Classical.choose (W2.rank_lower p) + n + 2

theorem fixedPrimeTruncation_pos
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) (n : ℕ) :
    0 < fixedPrimeTruncation P W1 W2 p n := by
  unfold fixedPrimeTruncation
  omega

theorem fixedPrimeTruncation_tendsto
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) :
    Tendsto (fixedPrimeTruncation P W1 W2 p) atTop atTop := by
  have hstrict : StrictMono (fixedPrimeTruncation P W1 W2 p) := by
    intro m n hmn
    unfold fixedPrimeTruncation
    omega
  exact hstrict.tendsto_atTop

/-- The WX02 rank estimate, evaluated along the selected fixed-prime
truncation, dominates the linearly growing lower bound 7 κₚ (n+1). -/
theorem fixedPrimeRankLower
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) (n : ℕ) :
    W2.kappa p * ((7 * (n + 1) : ℕ) : ℝ) ≤
      (W2.dimension p (fixedPrimeTruncation P W1 W2 p n) : ℝ) := by
  have h0le :
      Classical.choose (W2.rank_lower p) ≤
        fixedPrimeTruncation P W1 W2 p n := by
    unfold fixedPrimeTruncation
    omega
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
  have hrankAll := Classical.choose_spec (W2.rank_lower p)
  exact hscale.trans (hrankAll _ h0le)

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

/-- The dimension tends to infinity: compare it with the positive linear
function 7 κₚ n, then use the standard atTop filter lemmas. -/
theorem fixedPrimeDimension_tendsto
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) :
    Tendsto
      (fun n => W2.dimension p (fixedPrimeTruncation P W1 W2 p n))
      atTop atTop := by
  have hlinear :
      Tendsto (fun n : ℕ => (7 * W2.kappa p) * (n : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : 0 < (7 : ℝ) * W2.kappa p)
  have hreal :
      Tendsto
        (fun n : ℕ =>
          (W2.dimension p (fixedPrimeTruncation P W1 W2 p n) : ℝ))
        atTop atTop := by
    apply Filter.tendsto_atTop_mono
      (f := fun n : ℕ => (7 * W2.kappa p) * (n : ℝ))
    · intro n
      have hsucc : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ n
      have hscale :
          (7 * W2.kappa p) * (n : ℝ) ≤
            W2.kappa p * ((7 * (n + 1) : ℕ) : ℝ) := by
        calc
          (7 * W2.kappa p) * (n : ℝ) =
              W2.kappa p * ((7 * n : ℕ) : ℝ) := by
                push_cast
                ring
          _ ≤ W2.kappa p * ((7 * (n + 1) : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left
            · exact_mod_cast Nat.mul_le_mul_left 7 (Nat.le_succ n)
            · exact (W2.kappa_pos p).le
      exact hscale.trans (fixedPrimeRankLower P W1 W2 p n)
    · exact hlinear
  refine Filter.tendsto_atTop.2 ?_
  intro N
  filter_upwards [hreal.eventually_ge_atTop (N : ℝ)] with n hn
  exact_mod_cast hn

/-- WX03 is a derived consequence of the quantitative rank lower bound
already present in WX02. No additional prime-distribution input is used. -/
theorem wxFixedPrimeScaling_of_kreinRank
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1) :
    WX_FIXED_PRIME_SCALING P W1 W2 where
  truncation := fixedPrimeTruncation P W1 W2
  truncation_pos := fixedPrimeTruncation_pos P W1 W2
  truncation_tendsto := fixedPrimeTruncation_tendsto P W1 W2
  dimension_pos := fixedPrimeDimension_pos P W1 W2
  dimension_tendsto := fixedPrimeDimension_tendsto P W1 W2

end NumberTheory.FrontdoorSpecialisation1
