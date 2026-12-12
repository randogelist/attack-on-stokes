import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Ring.Real

/-!
BX04. Shifting a finite family of series with a common cutoff.
For the order-one term, cancellation takes place before the limit.
-/

open Filter
open scoped Topology

namespace OddZetaTwoThirds.Poles

private theorem shift_block (f : ℕ → ℝ) (N k : ℕ) :
    (∑ ν ∈ Finset.range N, f (ν + k)) =
      (∑ ν ∈ Finset.range N, f ν) + (∑ l ∈ Finset.range k, f (N + l)) -
      (∑ l ∈ Finset.range k, f l) := by
  rw [← Finset.sum_range_add f N k, Nat.add_comm N k, Finset.sum_range_add f k N,
    add_sub_cancel_left]
  exact Finset.sum_congr rfl fun ν _ => congrArg f (Nat.add_comm ν k)

/-- Exact separation of the common prefix and the two boundary blocks. -/
theorem shifted_prefix (S : Finset ℕ) (a f : ℕ → ℝ) (N : ℕ) :
    (∑ ν ∈ Finset.range N, ∑ k ∈ S, a k * f (ν + k)) =
      (∑ k ∈ S, a k) * (∑ ν ∈ Finset.range N, f ν) +
      (∑ k ∈ S, a k * ∑ l ∈ Finset.range k, f (N + l)) -
      (∑ k ∈ S, a k * ∑ l ∈ Finset.range k, f l) := by
  rw [Finset.sum_comm, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [← Finset.mul_sum, shift_block, mul_sub, mul_add]

private theorem tendsto_sum_zero (S : Finset ℕ) (g : ℕ → ℕ → ℝ)
    (h : ∀ i ∈ S, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ i ∈ S, g i N) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (f := g) (a := fun _ => (0 : ℝ)) S h

/-- The upper boundary blocks have fixed finite lengths and tend to zero.
The only other limit required is that of the weighted common prefix. -/
theorem tendsto_shifted_prefix (S : Finset ℕ) (a : ℕ → ℝ) {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop (𝓝 0))
    (hc : Tendsto (fun N => (∑ k ∈ S, a k) * ∑ ν ∈ Finset.range N, f ν)
      atTop (𝓝 c)) :
    Tendsto (fun N => ∑ ν ∈ Finset.range N, ∑ k ∈ S, a k * f (ν + k))
      atTop (𝓝 (c - ∑ k ∈ S, a k * ∑ l ∈ Finset.range k, f l)) := by
  have ht : Tendsto (fun N => ∑ k ∈ S, a k * ∑ l ∈ Finset.range k, f (N + l))
      atTop (𝓝 0) := by
    refine tendsto_sum_zero S (fun k N => a k * ∑ l ∈ Finset.range k, f (N + l)) ?_
    intro k _
    have hblock := tendsto_sum_zero (Finset.range k) (fun l N => f (N + l))
      (fun l _ => hf.comp (tendsto_add_atTop_nat l))
    simpa only [mul_zero] using hblock.const_mul (a k)
  simp only [shifted_prefix S a f]
  simpa only [add_zero] using
    (hc.add ht).sub_const (∑ k ∈ S, a k * ∑ l ∈ Finset.range k, f l)

/-- The harmonic case of [PF]. No convergence of the unshifted series is
assumed. The coefficient sum kills its common prefix at every cutoff. -/
theorem tendsto_shifted_prefix_of_sum_zero {n : ℕ} {a f : ℕ → ℝ}
    (ha : (∑ k ∈ Finset.range (n + 1), a k) = 0)
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun N => ∑ ν ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
      a k * f (ν + k)) atTop
      (𝓝 (-(∑ k ∈ Finset.range (n + 1), a k * ∑ l ∈ Finset.range k, f l))) := by
  have hc : Tendsto (fun N => (∑ k ∈ Finset.range (n + 1), a k) *
      ∑ ν ∈ Finset.range N, f ν) atTop (𝓝 0) := by
    simp only [ha, zero_mul]
    exact tendsto_const_nhds
  simpa only [zero_sub] using tendsto_shifted_prefix (Finset.range (n + 1)) a hf hc

/-- For summable orders the common term is the full sum multiplied by
the sum of the coefficients, which may be nonzero. -/
theorem tendsto_shifted_prefix_of_summable (n : ℕ) (a : ℕ → ℝ) {f : ℕ → ℝ}
    (hf : Summable f) :
    Tendsto (fun N => ∑ ν ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
      a k * f (ν + k)) atTop
      (𝓝 ((∑ k ∈ Finset.range (n + 1), a k) * (∑' ν, f ν) -
        ∑ k ∈ Finset.range (n + 1), a k * ∑ l ∈ Finset.range k, f l)) :=
  tendsto_shifted_prefix (Finset.range (n + 1)) a hf.tendsto_atTop_zero
    (hf.hasSum.tendsto_sum_nat.const_mul _)

end OddZetaTwoThirds.Poles
