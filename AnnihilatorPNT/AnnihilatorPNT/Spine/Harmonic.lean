import Mathlib

set_option autoImplicit false

noncomputable section

namespace AnnihilatorPNT

open Filter
open scoped Topology

/-- In both sums the term at zero is zero by real division in Lean. -/
def oddZeta (k : ℕ) : ℝ :=
  ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k + 3)

/-- The partial sum stops at the index immediately preceding r. -/
def harmonic (r k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range r, 1 / (n : ℝ) ^ (2 * k + 3)

theorem harmonic_tendsto (k : ℕ) :
    Tendsto (fun r => harmonic r k) atTop (𝓝 (oddZeta k)) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 * k + 3)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  exact h.hasSum.tendsto_sum_nat

/-- Multiplication by r costs at most one power of the summation index
in the tail, leaving a convergent series even when k is zero. -/
theorem harmonic_rate (k : ℕ) :
    Tendsto (fun r : ℕ => (r : ℝ) * (harmonic r k - oddZeta k)) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ (2 * k + 3)
  let g : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ (2 * k + 2)
  have hf : Summable f := (Real.summable_one_div_nat_pow (p := 2 * k + 3)).mpr (by omega)
  have hg : Summable g := (Real.summable_one_div_nat_pow (p := 2 * k + 2)).mpr (by omega)
  have htail (r : ℕ) :
      (r : ℝ) * (oddZeta k - harmonic r k) = ∑' n : ℕ, (r : ℝ) * f (n + r) := by
    have hsplit : harmonic r k + (∑' n : ℕ, f (n + r)) = oddZeta k :=
      hf.sum_add_tsum_nat_add r
    have hs := (summable_nat_add_iff (f := f) r).2 hf
    rw [hs.tsum_mul_left, ← hsplit, add_sub_cancel_left]
  have hterm (r n : ℕ) : (r : ℝ) * f (n + r) ≤ g (n + r) := by
    by_cases hz : n + r = 0
    · have hr : r = 0 := by omega
      rw [hr, Nat.cast_zero, zero_mul]
      dsimp only [g]
      positivity
    have hp : (0 : ℝ) < ((n + r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have hr : (r : ℝ) ≤ ((n + r : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    calc
      _ ≤ ((n + r : ℕ) : ℝ) * f (n + r) :=
        mul_le_mul_of_nonneg_right hr (by dsimp only [f]; positivity)
      _ = g (n + r) := by
        dsimp only [f, g]
        rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ]
        field_simp
  have hnon (r : ℕ) : 0 ≤ (r : ℝ) * (oddZeta k - harmonic r k) := by
    rw [htail]
    exact tsum_nonneg fun n => by dsimp only [f]; positivity
  have hle (r : ℕ) :
      (r : ℝ) * (oddZeta k - harmonic r k) ≤ ∑' n : ℕ, g (n + r) := by
    rw [htail]
    exact Summable.tsum_le_tsum (hterm r)
      (((summable_nat_add_iff (f := f) r).2 hf).mul_left (r : ℝ))
      ((summable_nat_add_iff (f := g) r).2 hg)
  have ht : Tendsto (fun r : ℕ => (r : ℝ) * (oddZeta k - harmonic r k)) atTop (𝓝 0) :=
    squeeze_zero hnon hle (tendsto_sum_nat_add g)
  simpa only [← mul_neg, neg_sub, neg_zero] using ht.neg

end AnnihilatorPNT

end
