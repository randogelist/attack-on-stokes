import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! The generating function of the shifted zeta coefficients starts at
order two. The linear logarithmic term is cancelled before summation. -/

noncomputable section

namespace OZDI.FixedPair

def gen (n : ℕ) : ℂ :=
  if n < 2 then 0 else riemannZeta (n : ℂ) / (n : ℂ)

private def logTerm (z : ℂ) (n j : ℕ) : ℂ :=
  if n < 2 then 0 else (z / ((j : ℂ) + 1)) ^ n / (n : ℂ)

private theorem norm_succ (j : ℕ) : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
  simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (j + 1)

private theorem logTerm_bound (z : ℂ) (n j : ℕ) :
    ‖logTerm z n j‖ ≤ ‖z‖ ^ n * (1 / ((j : ℝ) + 1) ^ 2) := by
  by_cases hn : n < 2
  · rw [logTerm, if_pos hn, norm_zero]
    positivity
  have hn' : 2 ≤ n := Nat.le_of_not_gt hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
  rw [logTerm, if_neg hn, norm_div, norm_pow, norm_div, norm_succ,
    Complex.norm_natCast, div_pow]
  calc
    _ ≤ ‖z‖ ^ n / ((j : ℝ) + 1) ^ n := div_le_self (by positivity) hn1
    _ ≤ ‖z‖ ^ n / ((j : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hj hn')
    _ = _ := div_eq_mul_one_div _ _

private theorem logTerm_summable (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    Summable (Function.uncurry (logTerm z)) := by
  have h₁ : Summable (fun n : ℕ => ‖z‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg z) (hz.trans (by norm_num))
  have h₂ : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun j : ℕ => 1 / (j : ℝ) ^ 2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have h := h₁.mul_of_nonneg h₂ (fun n => pow_nonneg (norm_nonneg z) n)
    (fun j => show 0 ≤ 1 / ((j : ℝ) + 1) ^ 2 by positivity)
  exact h.of_norm_bounded (fun p => logTerm_bound z p.1 p.2)

private theorem logTerm_sum_n (z : ℂ) (hz : ‖z‖ < 1 / 2) (j : ℕ) :
    (∑' n : ℕ, logTerm z n j) =
      -Complex.log (1 - z / ((j : ℂ) + 1)) - z / ((j : ℂ) + 1) := by
  let w := z / ((j : ℂ) + 1)
  have hw : ‖w‖ < 1 := by
    dsimp [w]
    rw [norm_div, norm_succ]
    exact (div_le_self (norm_nonneg z) (le_add_of_nonneg_left (Nat.cast_nonneg j))).trans_lt
      (hz.trans (by norm_num))
  have he : (fun n : ℕ => logTerm z n j) =
      (fun n : ℕ => w ^ n / (n : ℂ)) - (fun n : ℕ => if n = 1 then w else 0) := by
    funext n
    by_cases hn : n < 2
    · have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl <;> simp [logTerm, w]
    · have hn1 : n ≠ 1 := by omega
      simp only [logTerm, if_neg hn, Pi.sub_apply, if_neg hn1, sub_zero, w]
  have hs : HasSum (fun n : ℕ => logTerm z n j) (-Complex.log (1 - w) - w) := by
    rw [he]
    exact (Complex.hasSum_taylorSeries_neg_log hw).sub (hasSum_ite_eq (1 : ℕ) w)
  exact hs.tsum_eq

private theorem logTerm_sum_j (z : ℂ) (n : ℕ) :
    (∑' j : ℕ, logTerm z n j) = gen n * z ^ n := by
  by_cases hn : n < 2
  · simp [logTerm, gen, hn]
  have hn' : 1 < n := by omega
  have hnC : 1 < (n : ℂ).re := by simp [hn']
  have he (j : ℕ) : logTerm z n j =
      (1 / ((j : ℂ) + 1) ^ n) * (z ^ n / (n : ℂ)) := by
    rw [logTerm, if_neg hn, div_pow]
    simp only [div_eq_mul_inv]
    ring
  simp_rw [he]
  rw [tsum_mul_right, gen, if_neg hn, zeta_eq_tsum_one_div_nat_add_one_cpow hnC]
  simp only [Complex.cpow_natCast, div_eq_mul_inv]
  ring

theorem log_summable (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    Summable (fun j : ℕ =>
      -Complex.log (1 - z / ((j : ℂ) + 1)) - z / ((j : ℂ) + 1)) := by
  have h : Summable (fun j : ℕ => ∑' n : ℕ, logTerm z n j) :=
    (logTerm_summable z hz).prod_symm.prod
  simpa only [logTerm_sum_n z hz] using h

theorem log_series (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    HasSum (fun n : ℕ => gen n * z ^ n)
      (∑' j : ℕ, (-Complex.log (1 - z / ((j : ℂ) + 1)) - z / ((j : ℂ) + 1))) := by
  have h := logTerm_summable z hz
  have hs : Summable (fun n : ℕ => ∑' j : ℕ, logTerm z n j) := h.prod
  have he : (∑' j : ℕ, ∑' n : ℕ, logTerm z n j) =
      ∑' n : ℕ, ∑' j : ℕ, logTerm z n j := h.tsum_comm
  have hp := hs.hasSum
  rw [← he] at hp
  simpa only [logTerm_sum_n z hz, logTerm_sum_j] using hp

end OZDI.FixedPair

end
