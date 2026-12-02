import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Dyadic estimates for the zero sum in a truncated explicit formula. A finite
set may index either distinct zeros with their analytic multiplicities or all
individual occurrences with unit weights. -/

noncomputable section

namespace AHVR.PrimeReconstruction

/-- A dyadic shell count with multiplicities bounds the truncated reciprocal
sum on the critical line. The real parameter `L` allows an additive conductor
term in the count. The low band includes zeros at ordinate zero. -/
theorem dyadic_zero_reciprocal_bound {ι : Type*} (Z : Finset ι) (z : ι → ℂ)
    (m : ι → ℕ) (K : ℕ) (A B L : ℝ) (hA : 0 ≤ A)
    (hre : ∀ i ∈ Z, (z i).re = 1 / 2)
    (hlow : (∑ i ∈ Z.filter (fun i => |(z i).im| ≤ 1), (m i : ℝ)) ≤ B)
    (hcount : ∀ j : ℕ, j < K →
      (∑ i ∈ Z.filter (fun i => (2 : ℝ) ^ j < |(z i).im| ∧
        |(z i).im| ≤ (2 : ℝ) ^ (j + 1)), (m i : ℝ)) ≤
          A * (L + (j : ℝ) + 1) * (2 : ℝ) ^ j) :
    (∑ i ∈ Z.filter (fun i => |(z i).im| ≤ (2 : ℝ) ^ K), (m i : ℝ) / ‖z i‖) ≤
      2 * B + A * (K : ℝ) * (L + (K : ℝ)) := by
  classical
  let band (j : ℕ) := Z.filter (fun i => |(z i).im| ≤ (2 : ℝ) ^ j)
  let shell (j : ℕ) := Z.filter (fun i => (2 : ℝ) ^ j < |(z i).im| ∧
    |(z i).im| ≤ (2 : ℝ) ^ (j + 1))
  have splitBand (j : ℕ) : band (j + 1) = band j ∪ shell j := by
    have hinc : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
    ext i
    simp only [band, shell, Finset.mem_filter, Finset.mem_union]
    grind
  have disjointBand (j : ℕ) : Disjoint (band j) (shell j) :=
    Finset.disjoint_left.mpr fun _ hi hj =>
      (not_lt_of_ge (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hj).2.1
  have mass_bound (S : Finset ι) {r : ℝ} (hr : 0 < r) (hn : ∀ i ∈ S, r ≤ ‖z i‖) :
      (∑ i ∈ S, (m i : ℝ) / ‖z i‖) ≤ (∑ i ∈ S, (m i : ℝ)) / r := by
    calc
      _ ≤ ∑ i ∈ S, (m i : ℝ) / r :=
        Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr (hn i hi)
      _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]
  have base : (∑ i ∈ band 0, (m i : ℝ) / ‖z i‖) ≤ 2 * B := by
    have low : (∑ i ∈ band 0, (m i : ℝ)) ≤ B := by simpa only [band, pow_zero] using hlow
    have hn (i : ι) (hi : i ∈ band 0) : (1 / 2 : ℝ) ≤ ‖z i‖ := by
      simpa only [hre i (Finset.mem_filter.mp hi).1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        using Complex.abs_re_le_norm (z i)
    calc
      _ ≤ _ := mass_bound (band 0) (by norm_num) hn
      _ ≤ B / (1 / 2) := div_le_div_of_nonneg_right low (by norm_num)
      _ = _ := by ring
  have shellBound (j : ℕ) (hj : j < K) :
      (∑ i ∈ shell j, (m i : ℝ) / ‖z i‖) ≤ A * (L + (j : ℝ) + 1) := by
    have hp : 0 < (2 : ℝ)^j := by positivity
    have hn (i : ι) (hi : i ∈ shell j) : (2 : ℝ)^j ≤ ‖z i‖ :=
      (Finset.mem_filter.mp hi).2.1.le.trans (Complex.abs_im_le_norm (z i))
    exact (mass_bound (shell j) hp hn).trans ((div_le_iff₀ hp).mpr (hcount j hj))
  have bound : ∀ k : ℕ, k ≤ K →
      (∑ i ∈ band k, (m i : ℝ) / ‖z i‖) ≤ 2 * B + A * (k : ℝ) * (L + (k : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [Nat.cast_zero, mul_zero, zero_mul, add_zero] using base
    | succ k ih =>
      intro hk
      have hk' : k < K := hk
      rw [splitBand k, Finset.sum_union (disjointBand k)]
      calc
        _ ≤ (2 * B + A * (k : ℝ) * (L + (k : ℝ))) + A * (L + (k : ℝ) + 1) :=
          add_le_add (ih hk'.le) (shellBound k hk')
        _ ≤ _ := by
          push_cast
          nlinarith [mul_nonneg hA (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact bound K le_rfl

end AHVR.PrimeReconstruction
