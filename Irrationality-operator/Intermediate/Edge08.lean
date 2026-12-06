import Intermediate.LacunaryCore
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independent conversion from the eventual lacunary term envelope to
the actual tail bound. No other intermediate edge is imported. -/
namespace IrrationalityOperator.Intermediate

open BigOperators

private theorem e08_partialSum_eq_sum (A B : ℕ → ℕ) (n : ℕ) :
    partialSum A B n = ∑ j ∈ Finset.range n, seriesTerm A B j := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => simp only [partialSum, Finset.sum_range_succ, ih]

/-- The exponential majorant decreases by a factor at most one half at
every step. The eventual term envelope therefore bounds each actual tail
by twice its first majorant term. -/
theorem E08_lacunary_tail_envelope (A B : ℕ → ℕ) (b d : ℕ)
    (hb : 2 ≤ b) (hd : 3 ≤ d)
    (hs : Summable (seriesTerm A B))
    (hbound : ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      seriesTerm A B j ≤
        Real.exp (-(3/4 : ℝ) * (d : ℝ)^j * Real.log (b : ℝ))) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      seriesValue A B - partialSum A B n ≤ lacunaryV b d n := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbpos : 0 < (b : ℝ) := by linarith
  have hdpos : 0 < (d : ℝ) := by linarith
  have hL : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hhalf : (1 : ℝ) / (b : ℝ) ≤ (1 : ℝ) / 2 := by
    apply (div_le_div_iff₀ hbpos (by norm_num : (0 : ℝ) < 2)).2
    simpa only [one_mul] using hbR
  let q : ℕ → ℝ := fun j =>
    Real.exp (-(3/4 : ℝ) * (d : ℝ)^j * Real.log (b : ℝ))
  have hratio (j : ℕ) : q (j + 1) ≤ (1/2 : ℝ) * q j := by
    have hpow : (1 : ℝ) ≤ (d : ℝ)^j := one_le_pow₀ (by linarith)
    have hcoef : (1 : ℝ) ≤ (3/4 : ℝ) * (d : ℝ)^j * ((d : ℝ) - 1) := by
      calc
        (1 : ℝ) ≤ (3/4 : ℝ) * 1 * 2 := by norm_num
        _ ≤ (3/4 : ℝ) * (d : ℝ)^j * ((d : ℝ) - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num))
            (by linarith) (by norm_num) (by positivity)
    have hscaled := mul_le_mul_of_nonneg_right hcoef hL.le
    have hexponent :
        -(3/4 : ℝ) * (d : ℝ)^(j + 1) * Real.log (b : ℝ) ≤
          -(3/4 : ℝ) * (d : ℝ)^j * Real.log (b : ℝ) - Real.log (b : ℝ) := by
      rw [pow_succ]
      nlinarith only [hscaled]
    calc
      q (j + 1) ≤ Real.exp
          (-(3/4 : ℝ) * (d : ℝ)^j * Real.log (b : ℝ) - Real.log (b : ℝ)) :=
        Real.exp_le_exp.mpr hexponent
      _ = q j / (b : ℝ) := by rw [Real.exp_sub, Real.exp_log hbpos]
      _ = ((1 : ℝ) / (b : ℝ)) * q j := by ring
      _ ≤ (1/2 : ℝ) * q j :=
        mul_le_mul_of_nonneg_right hhalf (Real.exp_nonneg _)
  obtain ⟨N, hN⟩ := hbound
  refine ⟨N, fun n hn => ?_⟩
  have hgeom (k : ℕ) : q (k + n) ≤ (1/2 : ℝ)^k * q n := by
    have hk := le_geom (u := fun i : ℕ => q (i + n))
      (c := (1/2 : ℝ)) (by norm_num) k (by
        intro i hi
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using hratio (i + n))
    simpa only [Nat.zero_add] using hk
  have ht : Summable (fun k : ℕ => seriesTerm A B (k + n)) :=
    (summable_nat_add_iff n).2 hs
  have hsum : (∑' k : ℕ, seriesTerm A B (k + n)) ≤ 2 * q n := by
    apply hasSum_le (fun k => ?_) ht.hasSum (hasSum_geometric_two.mul_right (q n))
    exact (hN (k + n) (le_trans hn (Nat.le_add_left n k))).trans (hgeom k)
  have hsplit : partialSum A B n + (∑' k : ℕ, seriesTerm A B (k + n)) =
      seriesValue A B := by
    simpa only [e08_partialSum_eq_sum, seriesValue] using hs.sum_add_tsum_nat_add n
  calc
    seriesValue A B - partialSum A B n =
        ∑' k : ℕ, seriesTerm A B (k + n) := by linarith only [hsplit]
    _ ≤ 2 * q n := hsum
    _ = lacunaryV b d n := rfl

end IrrationalityOperator.Intermediate
