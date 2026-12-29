import ArithmeticExpNormal.Spine.Series

/-! The cutoff in BX04 controls each complete row with the same error budget. -/
namespace ArithmeticExpNormal.Series

open Finset Filter
open scoped Topology
set_option autoImplicit false

variable {d : ℕ}

private theorem row_power (B : RMat d) (c : ℕ)
    (hB : ∀ i, ∑ j, |B i j| ≤ (c : ℝ)) (n : ℕ) (i : Fin d) :
    ∑ j, |(B ^ n) i j| ≤ (c : ℝ)^n := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply, apply_ite abs]
  | succ n ih =>
    rw [pow_succ' B, pow_succ' (c : ℝ)]
    calc
      _ ≤ ∑ j, ∑ k, |B i k| * |(B ^ n) k j| := by
        apply Finset.sum_le_sum
        intro j _
        rw [Matrix.mul_apply]
        simpa only [abs_mul] using
          Finset.abs_sum_le_sum_abs (fun k => B i k * (B ^ n) k j) Finset.univ
      _ = ∑ k, |B i k| * (∑ j, |(B ^ n) k j|) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ k, |B i k| * (c : ℝ)^n :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih k) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hB i) (by positivity)

private theorem row_term (A : ZMat d) (b : ℕ) (hb : 0 < b) (i : Fin d) (n : ℕ) :
    ∑ j, |term (scaled A b) n i j| ≤ (radius A b : ℝ)^n / n.factorial := by
  simp only [term, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
  rw [← Finset.mul_sum, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    (row_power _ _ (abs_row A b hb) n i) (by positivity)

private theorem row_tail (f : ℕ → Fin d → ℝ) (c n : ℕ)
    (hf : ∀ k, ∑ j, |f k j| ≤ (c : ℝ)^k / k.factorial) (m : ℕ)
    (hm : 4*c+n+1 ≤ m) :
    ∑ j, |(∑ k ∈ range (4*c+n+1), f k j) - ∑ k ∈ range m, f k j| ≤
      (1/2 : ℝ)^n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  let N := 4*c+n+1
  let g := fun k => ∑ j, |f k j|
  have hg (k : ℕ) : 0 ≤ g k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hg' : 0 ≤ ∑ k ∈ range r, g (N+k) := Finset.sum_nonneg fun k _ => hg (N+k)
  have bound := partial_bound g c n
    (fun k => by rw [abs_of_nonneg (hg k)]; exact hf k) (N+r) (Nat.le_add_right N r)
  rw [abs_sub_comm, Finset.sum_range_add_sub_sum_range g N r, abs_of_nonneg hg'] at bound
  calc
    _ ≤ ∑ j, ∑ k ∈ range r, |f (N+k) j| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_sub_comm, Finset.sum_range_add_sub_sum_range (fun k => f k j) N r]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ range r, g (N+k) := Finset.sum_comm
    _ ≤ _ := bound

/-- BX04, uniformly over all rows. Summing the tail bounds in this order
avoids a dimension factor in the error. -/
theorem BX04_rows (A : ZMat d) (b : ℕ) (i : Fin d) (hb : 0 < b) (n : ℕ) :
    ∑ j, |(approx A b i j n : ℝ) - target A b i j| ≤ (1/2 : ℝ)^n := by
  let f := fun k j => term (scaled A b) k i j
  have ht : Tendsto (fun m => ∑ j, |(approx A b i j n : ℝ) - ∑ k ∈ range m, f k j|)
      atTop (𝓝 (∑ j, |(approx A b i j n : ℝ) - target A b i j|)) := by
    refine tendsto_finsetSum
      (f := fun j m => |(approx A b i j n : ℝ) - ∑ k ∈ range m, f k j|)
      (a := fun j => |(approx A b i j n : ℝ) - target A b i j|) Finset.univ ?_
    intro j _
    have hj : HasSum (fun k => f k j) (target A b i j) := analyticInput A b i j
    have hc : Tendsto (fun _ : ℕ => (approx A b i j n : ℝ))
        atTop (𝓝 (approx A b i j n : ℝ)) := tendsto_const_nhds
    exact (hc.sub hj.tendsto_sum_nat).abs
  have he (j : Fin d) : (approx A b i j n : ℝ) =
      ∑ k ∈ range (4 * radius A b + n + 1), f k j :=
    BX03 A b i j hb _
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (4 * radius A b + n + 1)] with m hm
  simp only [he]
  exact row_tail f (radius A b) n (row_term A b hb i) m hm

/-- When the radius is zero every finite cutoff is exact, including n = 0. -/
theorem BX04_zero (A : ZMat d) (b : ℕ) (i j : Fin d) (hb : 0 < b)
    (hz : radius A b = 0) (n : ℕ) :
    (approx A b i j n : ℝ) = target A b i j := by
  have hB : scaled A b = 0 := by
    ext p q
    have hr := abs_row A b hb p
    rw [hz, Nat.cast_zero] at hr
    have hq : |scaled A b p q| ≤ ∑ k, |scaled A b p k| :=
      Finset.single_le_sum (f := fun k => |scaled A b p k|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ q)
    exact abs_eq_zero.mp (le_antisymm (hq.trans hr) (abs_nonneg _))
  unfold approx target
  rw [BX03 A b i j hb, hB, NormedSpace.exp_zero]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp [term]
  · intro k _ hk
    simp [term, zero_pow hk]

end ArithmeticExpNormal.Series
