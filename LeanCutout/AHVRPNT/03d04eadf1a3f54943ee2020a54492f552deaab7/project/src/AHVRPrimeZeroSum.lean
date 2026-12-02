import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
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
    have hinc : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := by
      rw [pow_succ]
      linarith [show 0 ≤ (2 : ℝ) ^ j by positivity]
    ext i
    simp only [band, shell, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hi, ht⟩
      by_cases hb : |(z i).im| ≤ (2 : ℝ) ^ j
      · exact Or.inl ⟨hi, hb⟩
      · exact Or.inr ⟨hi, lt_of_not_ge hb, ht⟩
    · rintro (⟨hi, ht⟩ | ⟨hi, _, ht⟩)
      · exact ⟨hi, ht.trans hinc⟩
      · exact ⟨hi, ht⟩
  have disjointBand (j : ℕ) : Disjoint (band j) (shell j) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hb : |(z i).im| ≤ (2 : ℝ) ^ j := (Finset.mem_filter.mp hi).2
    have hs : (2 : ℝ) ^ j < |(z i).im| := (Finset.mem_filter.mp hj).2.1
    exact (not_lt_of_ge hb) hs
  have base : (∑ i ∈ band 0, (m i : ℝ) / ‖z i‖) ≤ 2 * B := by
    calc
      _ ≤ ∑ i ∈ band 0, (m i : ℝ) * 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hr := Complex.abs_re_le_norm (z i)
        rw [hre i (Finset.mem_filter.mp hi).1] at hr
        have hn : (1 / 2 : ℝ) ≤ ‖z i‖ := by
          simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hr
        have hi' : 1 / ‖z i‖ ≤ 2 := by
          calc
            1 / ‖z i‖ ≤ 1 / (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hn
            _ = 2 := by norm_num
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg (m i) : (0 : ℝ) ≤ m i)
      _ = (∑ i ∈ band 0, (m i : ℝ)) * 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ B * 2 := mul_le_mul_of_nonneg_right
        (by simpa only [band, pow_zero] using hlow) (by norm_num)
      _ = 2 * B := mul_comm _ _
  have shellBound (j : ℕ) (hj : j < K) :
      (∑ i ∈ shell j, (m i : ℝ) / ‖z i‖) ≤ A * (L + (j : ℝ) + 1) := by
    have hpos : 0 < (2 : ℝ) ^ j := by positivity
    calc
      _ ≤ ∑ i ∈ shell j, (m i : ℝ) / (2 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro i hi
        have hheight : (2 : ℝ) ^ j < |(z i).im| := (Finset.mem_filter.mp hi).2.1
        have hnorm := hheight.le.trans (Complex.abs_im_le_norm (z i))
        have hinv := one_div_le_one_div_of_le hpos hnorm
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg (m i) : (0 : ℝ) ≤ m i)
      _ = (∑ i ∈ shell j, (m i : ℝ)) / (2 : ℝ) ^ j := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ (A * (L + (j : ℝ) + 1) * (2 : ℝ) ^ j) / (2 : ℝ) ^ j :=
        div_le_div_of_nonneg_right (hcount j hj) hpos.le
      _ = _ := by field_simp [hpos.ne']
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
