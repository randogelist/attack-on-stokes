import Frontdoor.DenominatorEdge
import Intermediate.Bridge10
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# FRONTDOOR: the constant-one sequence is the original anchor

The existing cubic summability theorem permits splitting off the first
two terms. The finite seed identity and the denominator index shift then
identify the FRONTDOOR value with the independently defined `alpha`.

Static source candidate; no Lean, Lake, or kernel execution was performed.
No additional axiom or analytic hypothesis is introduced.
-/

open scoped BigOperators

namespace NumberTheory.Frontdoor

theorem alpha_summable (b : ℕ) (hb : 2 ≤ b) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((b ^ (3 ^ k) + 1 : ℕ) : ℝ)) := by
  have hdisplay : Summable (fun k : ℕ ↦
      (1 : ℝ) / ((b : ℝ) ^ (3 ^ k) + 1)) :=
    (IrrationalityOperator.Intermediate.B10_cubic_summable b hb).congr
      (IrrationalityOperator.Intermediate.B10_cubic_term_eq b)
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hdisplay

theorem anchor_value (b : ℕ) (hb : 2 ≤ b) :
    value b (fun _ ↦ 1) = alpha b := by
  have hsplit := (alpha_summable b hb).sum_add_tsum_nat_add 2
  have hfirst :
      (∑ k ∈ Finset.range 2,
        (1 : ℝ) / ((b ^ (3 ^ k) + 1 : ℕ) : ℝ)) =
        1 / ((b : ℝ) + 1) + 1 / ((b : ℝ)^3 + 1) := by
    norm_num [Finset.sum_range_succ, Nat.cast_add, Nat.cast_pow]
  rw [hfirst] at hsplit
  unfold value
  rw [seed_fraction b hb]
  simpa only [alpha, denom, Nat.cast_one, Nat.add_assoc] using hsplit

end NumberTheory.Frontdoor
