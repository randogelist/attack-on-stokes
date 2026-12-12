import Spine.Moments
import Spine.GridSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section

namespace OddZetaTwoThirds

private theorem sum_blocks (w : ℕ → ℝ) {K : ℕ} (hK : 0 < K) (m : ℕ) :
    (∑ i ∈ Finset.range (K * m), w (i / K)) = (K : ℝ) * ∑ j ∈ Finset.range m, w j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    calc
      _ = ∑ _i ∈ Finset.range K, w m := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Nat.add_comm (K*m) i, Nat.add_mul_div_left _ _ hK,
          Nat.div_eq_of_lt (Finset.mem_range.mp hi), zero_add]
      _ = _ := by simp [nsmul_eq_mul]

/-- [S] for sorted points. If at most K points lie in a half-open unit
interval, the i-th point lies at or above Y + floor(i/K). -/
theorem GridBound.of_sorted {Y C : ℝ} {p r K : ℕ} {y f : ℕ → ℝ}
    (hY : 0 < Y) (hp : 2 ≤ p) (hscale : Y ≤ ((p-1 : ℕ) : ℝ))
    (hK : 0 < K) (hcard : K ≤ 16*r^2) (hC : 0 ≤ C)
    (hy : ∀ i, Y + ((i / K : ℕ) : ℝ) ≤ y i)
    (hf : ∀ i, |f i| ≤ C * (Y / y i)^p) : GridBound r C f := by
  let w (i : ℕ) := GridSum.weight Y p (i / K)
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    unfold w GridSum.weight
    positivity
  have hb : ∀ m : ℕ, ∑ i ∈ Finset.range m, w i ≤ (32 : ℝ) * r^2 := by
    intro m
    have hm : m ≤ K * m := by simpa using Nat.mul_le_mul_right m (show 1 ≤ K from hK)
    have hK' : (K : ℝ) ≤ 16 * (r : ℝ)^2 := by exact_mod_cast hcard
    calc
      _ ≤ ∑ i ∈ Finset.range (K*m), w i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun i _ _ => hw i)
      _ = (K : ℝ) * ∑ j ∈ Finset.range m, GridSum.weight Y p j :=
        sum_blocks (GridSum.weight Y p) hK m
      _ ≤ (K : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (GridSum.sum_weight_le hY hp hscale m) (Nat.cast_nonneg _)
      _ ≤ _ := by linarith only [hK']
  refine ⟨w, ∑' i, w i, (summable_of_sum_range_le hw hb).hasSum,
    Real.tsum_le_of_sum_range_le hw hb, ?_⟩
  intro i
  have hi : 0 < Y + ((i / K : ℕ) : ℝ) := by positivity
  refine (hf i).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact pow_le_pow_left₀ (div_nonneg hY.le (hi.trans_le (hy i)).le)
    (div_le_div_of_nonneg_left hY.le hi (hy i)) p

/-- In a periodic sorted grid with K points per period, every group of K
indices advances one unit. Only the lower bound on that advance is needed. -/
theorem rank_lower {K : ℕ} {y : ℕ → ℝ} (hy : Monotone y)
    (hstep : ∀ i, y i + 1 ≤ y (i+K)) (i : ℕ) :
    y 0 + ((i / K : ℕ) : ℝ) ≤ y i := by
  have step : ∀ j : ℕ, y 0 + (j : ℝ) ≤ y (j * K) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, Nat.cast_succ, ← add_assoc]
      exact (add_le_add_left ih 1).trans (hstep _)
  exact (step (i / K)).trans (hy (Nat.div_mul_le_self i K))

/-- The order s=2N+1 is already large enough for both exponents used in
the grid estimate, even when sn/4 is rounded down. -/
theorem grid_exponent {N n : ℕ} (hN : 24 ≤ N) (hn : 1 ≤ n) :
    11 * n + 1 ≤ (2 * N + 1) * n / 4 := by
  have hm := Nat.mul_le_mul_right n (show 49 ≤ 2*N+1 by omega)
  omega

/-- Convert a pointwise estimate at the normalized coordinates z_i into
the summable majorant used by the moment argument. The offset is zero
for a basis element and one after removing the initial term of the test. -/
theorem GridBound.of_normalized {z f : ℕ → ℝ} {a C : ℝ} {r p n K : ℕ}
    (hn : 1 ≤ n) (ha : 0 < a) (ha' : a ≤ 11)
    (hp : 11 * n + 1 ≤ p) (hK : 0 < K) (hcard : K ≤ 16*r^2) (hC : 0 ≤ C)
    (hy : ∀ i, (n : ℝ) * a + ((i / K : ℕ) : ℝ) ≤ (n : ℝ) * z i)
    (hf : ∀ i, |f i| ≤ C * (a / z i)^p) : GridBound r C f := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hscale : (n : ℝ) * a ≤ ((p-1 : ℕ) : ℝ) := by
    calc
      _ ≤ (n : ℝ) * 11 := mul_le_mul_of_nonneg_left ha' hn'.le
      _ ≤ _ := by exact_mod_cast (show n * 11 ≤ p-1 by omega)
  apply GridBound.of_sorted (y := fun i => (n : ℝ) * z i)
    (mul_pos hn' ha) (by omega : 2 ≤ p) hscale hK hcard hC hy
  intro i
  rw [mul_div_mul_left _ _ hn'.ne']
  exact hf i

end OddZetaTwoThirds

end
