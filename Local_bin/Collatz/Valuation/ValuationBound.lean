import CollatzCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators
namespace CollatzAV

def cumulativeValuation (T n : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, valuation (orbit t n)
def deficit (T n : ℕ) : ℝ := 2 * (T : ℝ) - cumulativeValuation T n
def stepLoss (u : ℕ) : ℝ := Real.log (4 * (u : ℝ) / (3 * (u : ℝ) + 1))
def totalLoss (T n : ℕ) : ℝ := ∑ t ∈ Finset.range T, stepLoss (orbit t n)
def kappa : ℝ := Real.log (6 / 5 : ℝ)
def badIndicator (n : ℕ) : ℝ := by
  classical
  exact if Bad n then 1 else 0

theorem kappa_pos : 0 < kappa := Real.log_pos (by norm_num)
theorem log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

theorem stepLoss_nonneg {u : ℕ} (hu : 0 < u) : 0 ≤ stepLoss u := by
  have h1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  apply Real.log_nonneg
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * u + 1)).mpr
  nlinarith

theorem stepLoss_ge_kappa {u : ℕ} (hu : 3 ≤ u) : kappa ≤ stepLoss u := by
  have h3 : (3 : ℝ) ≤ u := by exact_mod_cast hu
  apply Real.log_le_log (by norm_num : (0 : ℝ) < 6 / 5)
  apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5)
    (by positivity : (0 : ℝ) < 3 * u + 1)).mpr
  nlinarith

theorem stepLoss_identity {u : ℕ} (hu : 0 < u) :
    stepLoss u = Real.log (u : ℝ) - Real.log (syracuse u : ℝ) +
      (2 - (valuation u : ℝ)) * Real.log 2 := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hvR : (0 : ℝ) < syracuse u := by exact_mod_cast syracuse_pos u
  have hseam : (2 : ℝ) ^ valuation u * (syracuse u : ℝ) = 3 * (u : ℝ) + 1 := by
    exact_mod_cast valuation_seam u
  have hl := congrArg Real.log hseam
  rw [Real.log_mul (by positivity) (ne_of_gt hvR), Real.log_pow] at hl
  have hfour : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    calc
      Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ 2) := by norm_num
      _ = (2 : ℝ) * Real.log 2 := Real.log_pow 2 2
  unfold stepLoss
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (ne_of_gt huR), hfour]
  linarith

theorem deficit_succ (T n : ℕ) :
    deficit (T + 1) n = deficit T n + 2 - valuation (orbit T n) := by
  simp only [deficit, cumulativeValuation, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem totalLoss_identity {n : ℕ} (hn : 0 < n) (T : ℕ) :
    totalLoss T n = Real.log (oddPart n : ℝ) - Real.log (orbit T n : ℝ) +
      deficit T n * Real.log 2 := by
  induction T with
  | zero => simp [totalLoss, deficit, cumulativeValuation]
  | succ T ih =>
    have hs : totalLoss (T + 1) n = totalLoss T n + stepLoss (orbit T n) := by
      simp [totalLoss, Finset.sum_range_succ]
    rw [hs, ih, stepLoss_identity (orbit_pos hn T), deficit_succ, orbit_succ]
    ring

theorem totalLoss_nonneg {n : ℕ} (hn : 0 < n) (T : ℕ) : 0 ≤ totalLoss T n := by
  apply Finset.sum_nonneg
  intro t ht
  exact stepLoss_nonneg (orbit_pos hn t)

theorem bad_totalLoss_lower {n : ℕ} (hb : Bad n) (T : ℕ) :
    kappa * (T : ℝ) ≤ totalLoss T n := by
  have h : ∀ t, kappa ≤ stepLoss (orbit t n) := by
    intro t
    apply stepLoss_ge_kappa
    apply orbit_nonterminal_ge_three hb.1
    intro ht
    exact hb.2 ⟨t, ht⟩
  calc
    kappa * (T : ℝ) = ∑ t ∈ Finset.range T, kappa := by simp [mul_comm]
    _ ≤ totalLoss T n := Finset.sum_le_sum (fun t _ => h t)

theorem totalLoss_upper {n : ℕ} (hn : 0 < n) (T : ℕ) :
    totalLoss T n ≤ Real.log (n : ℝ) + deficit T n * Real.log 2 := by
  rw [totalLoss_identity hn T]
  have hlog : Real.log (oddPart n : ℝ) ≤ Real.log (n : ℝ) := by
    exact Real.log_le_log (by exact_mod_cast oddPart_pos hn) (by exact_mod_cast oddPart_le hn)
  have hnonneg : 0 ≤ Real.log (orbit T n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast orbit_pos hn T)
  linarith

theorem POINTWISE_VALUATION_BUDGET {n : ℕ} (hn : 0 < n) (T : ℕ) :
    kappa * (T : ℝ) * badIndicator n ≤
      Real.log (n : ℝ) + deficit T n * Real.log 2 := by
  classical
  by_cases hb : Bad n
  · simp only [badIndicator, ite_eq_left hb, mul_one]
    exact (bad_totalLoss_lower hb T).trans (totalLoss_upper hn T)
  · simp only [badIndicator, ite_eq_right hb, mul_zero]
    exact (totalLoss_nonneg hn T).trans (totalLoss_upper hn T)

end CollatzAV
