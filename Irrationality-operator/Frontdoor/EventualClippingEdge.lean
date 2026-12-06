import Frontdoor.ClippingCriterionEdge
import Frontdoor.GeometricGrowthEdge
import Frontdoor.InteriorWeightEdge
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring

/-!
# FRONTDOOR: the ceiling branch is eventually active

Positive inverse powers of the concrete denominators remain summable after
any fixed polynomial weight. Their terms therefore tend to zero. Applied
at exponents `exponent s` and `2 - exponent s`, this gives both real power
dominance estimates needed by the finite clipping criterion.

For every admitted base and interior parameter, both natural clipping
inequalities hold beyond a common index. Thus the actual weights eventually
equal the natural ceiling of the prescribed power, and the actual cover
widths have two-sided power bounds with constants one and two.

No dominance, summability, or clipping premise is left in the final
interior theorems. This module uses neither research axiom.
Static source candidate; native verification remains pending.
-/

open Filter
open scoped Topology

namespace NumberTheory.Frontdoor

/-- A shifted quadratic factor still leaves positive inverse powers
tending to zero. The three required summability facts are already proved
for the concrete cubic denominators. -/
theorem shifted_square_mul_denom_rpow_neg_tendsto_zero
    (b : ℕ) (hb : 2 ≤ b) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ =>
      ((n : ℝ) + 3)^2 * (denom b n : ℝ) ^ (-t))
      atTop (nhds (0 : ℝ)) := by
  have htwo : Tendsto (fun n : ℕ =>
      (n : ℝ)^2 * (denom b n : ℝ) ^ (-t)) atTop (nhds (0 : ℝ)) :=
    (summable_nat_pow_mul_denom_rpow_neg b hb t ht 2).tendsto_atTop_zero
  have hone : Tendsto (fun n : ℕ =>
      (n : ℝ)^1 * (denom b n : ℝ) ^ (-t)) atTop (nhds (0 : ℝ)) :=
    (summable_nat_pow_mul_denom_rpow_neg b hb t ht 1).tendsto_atTop_zero
  have hzero : Tendsto (fun n : ℕ =>
      (denom b n : ℝ) ^ (-t)) atTop (nhds (0 : ℝ)) :=
    (summable_denom_rpow_neg b hb t ht).tendsto_atTop_zero
  have hexpand :
      (fun n : ℕ => ((n : ℝ) + 3)^2 * (denom b n : ℝ) ^ (-t)) =
        (fun n : ℕ =>
          ((n : ℝ)^2 * (denom b n : ℝ) ^ (-t) +
            6 * ((n : ℝ)^1 * (denom b n : ℝ) ^ (-t))) +
          9 * (denom b n : ℝ) ^ (-t)) := by
    funext n
    ring
  rw [hexpand]
  simpa only [mul_zero, add_zero] using
    (htwo.add (hone.const_mul (6 : ℝ))).add (hzero.const_mul (9 : ℝ))

/-- Every fixed positive denominator power eventually dominates the
shifted quadratic cutoff in the actual weight definition. -/
theorem eventual_shifted_square_le_denom_rpow
    (b : ℕ) (hb : 2 ≤ b) (t : ℝ) (ht : 0 < t) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((n : ℝ) + 3)^2 ≤ (denom b n : ℝ) ^ t := by
  have hlimit := shifted_square_mul_denom_rpow_neg_tendsto_zero b hb t ht
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 3)^2 * (denom b n : ℝ) ^ (-t) < 1 :=
    (tendsto_order.1 hlimit).2 (1 : ℝ) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  refine ⟨N, ?_⟩
  intro n hn
  have hq : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
  have hpower : (0 : ℝ) < (denom b n : ℝ) ^ t :=
    Real.rpow_pos_of_pos hq t
  have hquot : ((n : ℝ) + 3)^2 / (denom b n : ℝ) ^ t < 1 := by
    simpa only [Real.rpow_neg hq.le t, div_eq_mul_inv] using hN n hn
  have hlt : ((n : ℝ) + 3)^2 < (denom b n : ℝ) ^ t := by
    simpa only [one_mul] using (div_lt_iff₀ hpower).1 hquot
  exact hlt.le

/-- Any exponent strictly below two eventually leaves the factor-eight
margin used by the finite natural-ceiling clipping criterion. -/
theorem eventual_eight_mul_denom_rpow_le_square
    (b : ℕ) (hb : 2 ≤ b) (a : ℝ) (ha : a < 2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      8 * (denom b n : ℝ) ^ a ≤ (denom b n : ℝ)^2 := by
  have hgap : 0 < 2 - a := sub_pos.mpr ha
  have hlimit : Tendsto (fun n : ℕ =>
      (denom b n : ℝ) ^ (-(2 - a))) atTop (nhds (0 : ℝ)) :=
    (summable_denom_rpow_neg b hb (2 - a) hgap).tendsto_atTop_zero
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (denom b n : ℝ) ^ (-(2 - a)) < (1 / 8 : ℝ) :=
    (tendsto_order.1 hlimit).2 (1 / 8 : ℝ) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  refine ⟨N, ?_⟩
  intro n hn
  have hq : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
  have he : -(2 - a) = a - 2 := by ring
  have hratio : (denom b n : ℝ) ^ (-(2 - a)) =
      (denom b n : ℝ) ^ a / (denom b n : ℝ)^2 := by
    rw [he, Real.rpow_sub hq a (2 : ℝ), Real.rpow_two]
  have hquot : (denom b n : ℝ) ^ a / (denom b n : ℝ)^2 < (1 / 8 : ℝ) := by
    simpa only [hratio] using hN n hn
  have hmul : (denom b n : ℝ) ^ a < (1 / 8 : ℝ) * (denom b n : ℝ)^2 :=
    (div_lt_iff₀ (pow_pos hq 2)).1 hquot
  linarith only [hmul]

/-- Both natural clipping inequalities eventually hold for each interior
parameter. This theorem has no remaining asymptotic premise. -/
theorem eventual_interior_clipping
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n + 3)^2 ≤ Nat.ceil ((denom b n : ℝ) ^ exponent s) ∧
      Nat.ceil ((denom b n : ℝ) ^ exponent s) ≤ ratio b n / 2 := by
  obtain ⟨Nlo, hNlo⟩ := eventual_shifted_square_le_denom_rpow
    b hb (exponent s) (exponent_pos s hs.le ht)
  obtain ⟨Nhi, hNhi⟩ := eventual_eight_mul_denom_rpow_le_square
    b hb (exponent s) (exponent_lt_two s hs)
  refine ⟨max Nlo Nhi, ?_⟩
  intro n hn
  exact interior_clipping_of_power_bounds b hb s n hs.le ht.le
    (hNlo n ((le_max_left Nlo Nhi).trans hn))
    (hNhi n ((le_max_right Nlo Nhi).trans hn))

/-- The actual clipped weight eventually equals the intended ceiling. -/
theorem eventual_weight_eq_ceil
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      weight b s n = Nat.ceil ((denom b n : ℝ) ^ exponent s) := by
  obtain ⟨N, hN⟩ := eventual_interior_clipping b hb s hs ht
  refine ⟨N, ?_⟩
  intro n hn
  exact weight_eq_ceil_of_clipping b s n (hN n hn).1 (hN n hn).2

/-- Unconditional interior power comparisons for the actual cover widths,
with explicit constants one and two. -/
theorem eventual_coverWidth_power_bounds
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (denom b n : ℝ) ^ (-(1 + exponent s)) ≤ coverWidth b s n ∧
      coverWidth b s n ≤ 2 * (denom b n : ℝ) ^ (-(1 + exponent s)) := by
  obtain ⟨N, hN⟩ := eventual_interior_clipping b hb s hs ht
  refine ⟨N, ?_⟩
  intro n hn
  exact coverWidth_rpow_bounds_of_clipping b s n
    (exponent_nonneg s hs.le ht.le) (hN n hn).1 (hN n hn).2

end NumberTheory.Frontdoor
