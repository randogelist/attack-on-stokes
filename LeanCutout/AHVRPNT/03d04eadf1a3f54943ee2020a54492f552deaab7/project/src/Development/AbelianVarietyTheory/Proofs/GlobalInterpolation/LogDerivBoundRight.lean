import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation

open Complex DirichletCharacter ArithmeticFunction

namespace GlobalTheory.GoodHeight

theorem exists_bound_right : ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (s : ℂ), 2 ≤ s.re → ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ B := by
  refine ⟨∑' n, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro N _ χ s hs
  have hs1 : 1 < s.re := by linarith
  have hsum2 : Summable (fun n => ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖) :=
    summable_norm_iff.mpr (LSeriesSummable_vonMangoldt (by norm_num))
  have key := LSeries_twist_vonMangoldt_eq χ hs1
  rw [← LFunction_eq_LSeries χ hs1, ← deriv_LFunction_eq_deriv_LSeries χ hs1] at key
  rw [← neg_neg (deriv (LFunction χ) s / LFunction χ s), ← neg_div, ← key, norm_neg]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum (fun n => ?_) ?_ hsum2)
  · exact summable_norm_iff.mpr (LSeriesSummable_twist_vonMangoldt χ hs1)
  · refine (LSeries.norm_term_le_of_re_le_re _ (show (2 : ℂ).re ≤ s.re by simpa using hs) n).trans
      (LSeries.norm_term_le 2 ?_)
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  · exact summable_norm_iff.mpr (LSeriesSummable_twist_vonMangoldt χ hs1)

end GlobalTheory.GoodHeight
