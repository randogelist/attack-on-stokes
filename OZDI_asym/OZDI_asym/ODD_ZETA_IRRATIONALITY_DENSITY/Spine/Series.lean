import OZDI_asym.Spine.Series
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The centered odd zeta values and a telescoping estimate for the terms from four onward. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.OddDensity

open Filter
open scoped Topology

/-- The real centered value. The next identification gives its full complex value. -/
def centered (j : ℕ) : ℝ := (riemannZeta ((2 * j + 3 : ℕ) : ℂ) - 1).re

private def atom (j n : ℕ) : ℝ := GP.weight (n + 1) * point (n + 1) ^ j

private theorem centered_complex (j : ℕ) :
    HasSum (fun n : ℕ => (atom j n : ℂ)) (riemannZeta ((2 * j + 3 : ℕ) : ℂ) - 1) := by
  have h : HasSum (fun n : ℕ => ((GP.weight n * point n ^ j : ℝ) : ℂ))
      (riemannZeta ((2 * j + 3 : ℕ) : ℂ)) := by
    simpa [shiftedJet, zetaJet, GP.feature, Complex.ofReal_mul, Complex.ofReal_pow]
      using shiftedJet_hasSum j (0, 0)
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h
  simpa [atom, GP.weight, point] using h

private theorem centered_real (j : ℕ) : HasSum (atom j) (centered j) := by
  simpa only [centered, Complex.ofReal_re] using Complex.hasSum_re (centered_complex j)

theorem centered_eq (j : ℕ) :
    (centered j : ℂ) = riemannZeta ((2 * j + 3 : ℕ) : ℂ) - 1 :=
  (Complex.hasSum_ofReal.mpr (centered_real j)).unique (centered_complex j)

private def term (k n : ℕ) : ℝ :=
  (1 / ((n : ℝ) + 2) ^ 5) * (1 / ((n : ℝ) + 2) ^ 2) ^ k

private theorem series (k : ℕ) : HasSum (term k) (centered (k + 1)) := by
  refine (centered_real (k + 1)).congr_fun ?_
  intro n
  simp only [atom, GP.weight, point, term, Nat.cast_add, Nat.cast_one]
  rw [pow_succ _ k]
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
  rw [← mul_assoc, mul_right_comm, div_mul_div_comm, one_mul, ← pow_add]

private def rest (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ) + 3) ^ 4)

private theorem fifth_step (t : ℝ) (ht : 0 < t) :
    1 / (t + 1) ^ 5 ≤ 1 / (4 * t ^ 4) - 1 / (4 * (t + 1) ^ 4) := by
  field_simp
  nlinarith only [ht, sq_nonneg t, pow_nonneg ht.le 3, pow_nonneg ht.le 4,
    pow_nonneg ht.le 5, pow_nonneg ht.le 6, pow_nonneg ht.le 7, pow_nonneg ht.le 8]

private theorem step (n : ℕ) :
    1 / (((n + 2 : ℕ) : ℝ) + 2) ^ 5 ≤ rest n - rest (n + 1) := by
  unfold rest
  push_cast
  rw [show (n : ℝ) + 2 + 2 = (n : ℝ) + 3 + 1 by ring,
    show (n : ℝ) + 1 + 3 = (n : ℝ) + 3 + 1 by ring]
  exact fifth_step _ (by positivity)

private theorem rest_sum (N : ℕ) :
    (∑ n ∈ Finset.range N, 1 / (((n + 2 : ℕ) : ℝ) + 2) ^ 5) + rest N ≤ rest 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    exact (add_le_add le_rfl (le_sub_iff_add_le.mp (step n))).trans ih

private theorem tail_estimate (k N : ℕ) :
    (∑ n ∈ Finset.range N, term k (n + 2)) ≤ rest 0 * (1 / 9 : ℝ) ^ k := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (1 / (((n + 2 : ℕ) : ℝ) + 2) ^ 5) * (1 / 9 : ℝ) ^ k := by
      refine Finset.sum_le_sum fun n _ => ?_
      have hs : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) + 2 := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hbase : 1 / (((n + 2 : ℕ) : ℝ) + 2) ^ 2 ≤ (1 / 9 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hs])
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase k)
        (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have hn : 0 ≤ rest N := by unfold rest; positivity
      exact mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right hn).trans (rest_sum N)) (by positivity)

def lead (k : ℕ) : ℝ := (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k

theorem lead_pos (k : ℕ) : 0 < lead k := by unfold lead; positivity

theorem lead_le (k : ℕ) : lead k ≤ centered (k + 1) := by
  have h : term k 0 = lead k := by norm_num [term, lead]
  rw [← h]
  refine ge_of_tendsto (series k).tendsto_sum_nat ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact Finset.single_le_sum (f := term k)
    (fun n _ => by unfold term; positivity) (Finset.mem_range.mpr hN)

theorem centered_le (k : ℕ) :
    centered (k + 1) ≤ lead k * (1 + (7 / 30 : ℝ) * (4 / 9 : ℝ) ^ k) := by
  have hs := series k
  rw [← hasSum_nat_add_iff' 2, Finset.sum_range_succ, Finset.sum_range_one] at hs
  have ht := le_of_tendsto' hs.tendsto_sum_nat (tail_estimate k)
  have he : rest 0 + 1 / (3 : ℝ) ^ 5 ≤ (1 / 32 : ℝ) * (7 / 30) := by
    norm_num [rest]
  have h0 : term k 0 = lead k := by norm_num [term, lead]
  have h1 : term k 1 = (1 / (3 : ℝ) ^ 5) * (1 / 9 : ℝ) ^ k := by norm_num [term]
  have hm : (1 / 4 : ℝ) ^ k * (4 / 9 : ℝ) ^ k = (1 / 9 : ℝ) ^ k := by
    rw [← mul_pow]
    norm_num
  rw [h0, h1] at ht
  have hb := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (1 / 9 : ℝ) ^ k)
  rw [← hm] at hb ht
  unfold lead at ht ⊢
  linarith only [ht, hb]

end Secondgen.Admission.OZDIAsym.OddDensity

end
