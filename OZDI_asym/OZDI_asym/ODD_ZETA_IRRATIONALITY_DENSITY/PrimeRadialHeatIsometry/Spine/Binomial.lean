import Mathlib.Data.Nat.Choose.Vandermonde
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeRadialHeatIsometry.Spine.Common

/-!
# Binomial moments and the overlap coefficients

The first identity works for any real argument by shifting the exponential
series. For the second, Vandermonde's identity at index r gives the finite
sum and the extra factorial in the denominator produces the weight 1/(k+1).
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry

private theorem factorial_cast_ne (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
  (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'

private theorem choose_factorials (q k : ℕ) :
    ((q + k).choose k : ℝ) * (q.factorial : ℝ) * (k.factorial : ℝ) =
      ((q + k).factorial : ℝ) := by
  exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial q k

private theorem pois_shift (x : ℝ) (q k : ℕ) :
    pois x (q + k) * ((q + k).choose k : ℝ) = pois x k * pois x q := by
  unfold pois
  rw [pow_add, div_mul_eq_mul_div, div_mul_div_comm,
    div_eq_div_iff (factorial_cast_ne (q + k))
      (mul_ne_zero (factorial_cast_ne k) (factorial_cast_ne q)),
    ← choose_factorials q k]
  ring

/-- Binomial moments of the unnormalized Poisson weights. -/
theorem pois_choose (x : ℝ) (k : ℕ) :
    HasSum (fun q : ℕ => pois x q * (q.choose k : ℝ)) (pois x k * Real.exp x) := by
  have he : HasSum (pois x) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hz : (∑ q ∈ Finset.range k, pois x q * (q.choose k : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hq), Nat.cast_zero, mul_zero]
  rw [← hasSum_nat_add_iff' k, hz, sub_zero]
  simp only [pois_shift]
  exact he.mul_left (pois x k)

private theorem overlap_choose (q r : ℕ) :
    overlap q r = ((q + (r + 1)).choose r : ℝ) / ((r : ℝ) + 1) := by
  have hf := choose_factorials (q + 1) r
  rw [show q + 1 + r = q + (r + 1) by omega] at hf
  rw [overlap, Nat.add_assoc q r 1, div_eq_div_iff
    (mul_ne_zero (factorial_cast_ne (q + 1)) (factorial_cast_ne (r + 1)))
    (by positivity : (r : ℝ) + 1 ≠ 0), ← hf, Nat.factorial_succ r,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private theorem overlap_term (q r k : ℕ) (hk : k ≤ r) :
    (q.choose k : ℝ) * ((r + 1).choose (r - k) : ℝ) / ((r : ℝ) + 1) =
      (q.choose k : ℝ) * (r.choose k : ℝ) / ((k : ℝ) + 1) := by
  have hs : (r + 1).choose (r - k) = (r + 1).choose (k + 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have hc : ((r : ℝ) + 1) * (r.choose k : ℝ) =
      ((r + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq r k
  rw [hs, div_eq_div_iff (by positivity : (r : ℝ) + 1 ≠ 0)
    (by positivity : (k : ℝ) + 1 ≠ 0), mul_assoc, ← hc]
  ring

/-- A common cutoff N works for every q as soon as r ≤ N. -/
theorem overlap_eq (q r N : ℕ) (hr : r ≤ N) :
    overlap q r = ∑ k ∈ Finset.range (N + 1),
      (q.choose k : ℝ) * (r.choose k : ℝ) / ((k : ℝ) + 1) := by
  calc
    overlap q r = ∑ k ∈ Finset.range (r + 1),
        (q.choose k : ℝ) * (r.choose k : ℝ) / ((k : ℝ) + 1) := by
      rw [overlap_choose, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.cast_mul]
      exact overlap_term q r k (Finset.mem_range_succ_iff.mp hk)
    _ = _ := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) ?_
      intro k _ hkr
      have hlt : r < k := lt_of_not_ge (fun h => hkr (Finset.mem_range_succ_iff.mpr h))
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_div]

#print axioms pois_choose
#print axioms overlap_eq

end PrimeRadialHeatIsometry

end
