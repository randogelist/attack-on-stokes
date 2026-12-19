import OZDI_asym.Spine.Series
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centering the singleton odd-zeta sequence at one

After removing the term at the integer 1, every geometric base is at
most 1/4. The remaining positive weights are dominated by a telescoping
series of total mass one.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.NumericalDensity

open Filter
open scoped Topology

private def tailTerm (r n : ℕ) : ℝ := GP.weight (n + 1) * point (n + 1) ^ r

private theorem tailTerm_pos (r n : ℕ) : 0 < tailTerm r n := by
  unfold tailTerm GP.weight point
  positivity

private theorem tail_limit (r : ℕ) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, tailTerm r n) atTop
      (𝓝 ‖riemannZeta ((2 * r + 3 : ℕ) : ℂ) - 1‖) := by
  have h : HasSum (fun n : ℕ => ((GP.weight n * point n ^ r : ℝ) : ℂ))
      (riemannZeta ((2 * r + 3 : ℕ) : ℂ)) := by
    simpa [shiftedJet, zetaJet, GP.feature, Complex.ofReal_mul, Complex.ofReal_pow]
      using shiftedJet_hasSum r (0, 0)
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h
  have htail : HasSum (fun n : ℕ => (tailTerm r n : ℂ))
      (riemannZeta ((2 * r + 3 : ℕ) : ℂ) - 1) := by
    simpa [tailTerm, GP.weight, point] using h
  refine htail.tendsto_sum_nat.norm.congr' (Eventually.of_forall fun N => ?_)
  change ‖∑ n ∈ Finset.range N, (tailTerm r n : ℂ)‖ =
    ∑ n ∈ Finset.range N, tailTerm r n
  rw [← Complex.ofReal_sum]
  exact Complex.norm_of_nonneg (Finset.sum_nonneg fun n _ => (tailTerm_pos r n).le)

private theorem weight_step (n : ℕ) :
    GP.weight (n + 1) ≤ 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
  let x := (n : ℝ) + 1
  have hx : 0 < x := by
    unfold x
    positivity
  have hsq : x ≤ (x + 1) ^ 2 := by nlinarith only [hx, sq_nonneg x]
  simp only [GP.weight, Nat.cast_add, Nat.cast_one]
  change 1 / (x + 1) ^ 3 ≤ 1 / x - 1 / (x + 1)
  calc
    _ ≤ 1 / (x * (x + 1)) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [show (x + 1) ^ 3 = (x + 1) ^ 2 * (x + 1) by ring]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = _ := by field_simp <;> ring

private theorem weight_sum (N : ℕ) :
    (∑ n ∈ Finset.range N, GP.weight (n + 1)) ≤ 1 := by
  suffices h : (∑ n ∈ Finset.range N, GP.weight (n + 1)) + 1 / ((N : ℝ) + 1) ≤ 1 from
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / ((N : ℝ) + 1))).trans h
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    exact (add_le_add le_rfl (le_sub_iff_add_le.mp (weight_step N))).trans ih

theorem zeta_center_bound (r : ℕ) :
    0 < ‖riemannZeta ((2 * r + 3 : ℕ) : ℂ) - 1‖ ∧
      ‖riemannZeta ((2 * r + 3 : ℕ) : ℂ) - 1‖ ≤ (1 / 4 : ℝ) ^ r := by
  constructor
  · refine (tailTerm_pos r 0).trans_le (ge_of_tendsto (tail_limit r) ?_)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact Finset.single_le_sum (f := tailTerm r)
      (fun n _ => (tailTerm_pos r n).le) (Finset.mem_range.mpr hN)
  · refine le_of_tendsto' (tail_limit r) ?_
    intro N
    calc
      _ ≤ ∑ n ∈ Finset.range N, GP.weight (n + 1) * (1 / 4 : ℝ) ^ r := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hbase : point (n + 1) ≤ (1 / 4 : ℝ) := by
          refine (point_strictAnti.antitone (by omega : 1 ≤ n + 1)).trans ?_
          norm_num [point]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (point_mem (n + 1)).1 hbase r) (GP.weight_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (weight_sum N)
          (show 0 ≤ (1 / 4 : ℝ) ^ r by positivity)

end Secondgen.Admission.OZDIAsym.NumericalDensity

end
