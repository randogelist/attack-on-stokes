import Variation

/-! Strictness, an exact monotone remainder and the critical power family. -/
noncomputable section
namespace Peng.Critical
open Finset OMA.S_arxiv_2606_27606
variable {N : ℕ} {x : ℕ → ℝ}

theorem profile_le_drops (cut : ∀ i, N < i → x i = 0)
    {i : ℕ} (hi : 1 ≤ i) : U x i ≤ totalDrops N x := by
  rw [← synth cut hi]
  apply sum_le_sum
  intro k _
  simp only [gate,drops]
  split
  · rw [mul_one]; exact le_max_left _ _
  · rw [mul_zero]; exact le_max_right _ _

theorem critical_variation_strict (N) (x : ℕ → ℝ) (cut : ∀ i, N < i → x i = 0)
    (cond : 400 * totalRises N x ≤ totalDrops N x)
    (nonzero : ∃ n : ℕ, 1 ≤ n ∧ 0 < x n) :
    C N x < 2 * A N x * E3 N x := by
  obtain ⟨i,hi,hx⟩ := nonzero
  have hp := lt_of_lt_of_le (mul_pos (pow_pos (cr_pos hi) 5) hx) (profile_le_drops cut hi)
  have := variation_remainder N x cut cond
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) this)

theorem critical_monotone_remainder (N) (x : ℕ → ℝ)
    (cut : ∀ i, N < i → x i = 0)
    (decr : ∀ n : ℕ, 1 ≤ n → n ≤ N →
       ((n+1:ℕ):ℝ) ^ (5/3:ℝ) * x (n+1) ≤ (n:ℝ) ^ (5/3:ℝ) * x n) :
    3/20 * x 1 ^ 3 ≤ 2 * A N x * E3 N x - C N x := by
  have hd (k) (hk : k ∈ Icc 1 N) : 0 ≤ diff x k := by
    unfold diff
    rw [U_eq,U_eq]
    exact sub_nonneg.mpr (decr k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
  have hr : totalRises N x = 0 :=
    sum_eq_zero fun k hk => max_eq_right (neg_nonpos.mpr (hd k hk))
  have hs := synth cut (a := 1) le_rfl
  have hp : totalDrops N x = x 1 := by
    rw [show x 1 = U x 1 by simp [U,cr], ← hs]
    refine sum_congr rfl fun k hk => ?_
    simp only [gate,if_pos (mem_Icc.mp hk).1,mul_one,drops,max_eq_left (hd k hk)]
  simpa only [hp,hr, mul_zero, zero_pow (by decide : (3:ℕ) ≠ 0),add_zero,sub_zero]
    using variation_bound N x cut

/-- All truncations of xₙ = n^(-5/3), with an explicit positive reserve. -/
def powerLaw (N i : ℕ) : ℝ := if i ≤ N then (i:ℝ) ^ (-(5/3:ℝ)) else 0

theorem power_law (N : ℕ) (hN : 1 ≤ N) :
    C N (powerLaw N) + 3/20 ≤ 2 * A N (powerLaw N) * E3 N (powerLaw N) := by
  have hp (i : ℕ) (hi : 1 ≤ i) (h : i ≤ N) :
      (i:ℝ) ^ (5/3:ℝ) * powerLaw N i = 1 := by
    rw [powerLaw,if_pos h, ← Real.rpow_add (by positivity : 0 < (i:ℝ)),add_neg_cancel,
      Real.rpow_zero]
  have h := critical_monotone_remainder N (powerLaw N)
    (fun i hi => if_neg (not_le.mpr hi)) (by
      intro i hi hin
      rw [hp i hi hin]
      by_cases h' : i+1 ≤ N
      · rw [hp (i+1) (by omega) h']
      · simp [powerLaw,h'])
  rw [show powerLaw N 1 = 1 by simp [powerLaw,hN],one_pow,mul_one] at h
  linarith

end Peng.Critical
