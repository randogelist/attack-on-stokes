import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHHalfBound
import Mathlib.Analysis.SpecificLimits.Basic

/-! Finite approximations with a rational error bound for each half-scale row. -/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter
open scoped Topology

def partialRow (y : ℕ → ℝ) (m r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range r, ((2 * j + 2).choose (2 * m + 1) : ℝ) *
    (1 / 2 : ℝ) ^ (2 * j + 2) * y j

def rowError (m r : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * m + 1) * (9 / 16 : ℝ) ^ (r + 1) * (16 / 7)

private def rowSummand (y : ℕ → ℝ) (m j : ℕ) : ℝ :=
  ((2 * j + 2).choose (2 * m + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2) * y j

private theorem rowSummand_nonneg {y : ℕ → ℝ} (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (m j : ℕ) : 0 ≤ rowSummand y m j := by
  unfold rowSummand
  exact mul_nonneg (by positivity) (hy j).1

private theorem row_choose_bound (n p : ℕ) :
    (n.choose p : ℝ) ≤ (1 / 2 + 1 : ℝ) ^ n * (2 : ℝ) ^ p := by
  have h : (1 / 2 : ℝ) ^ p * (n.choose p : ℝ) ≤ (1 / 2 + 1 : ℝ) ^ n := by
    by_cases hp : p ≤ n
    · rw [add_pow]
      have hmem : p ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hs := Finset.single_le_sum
        (f := fun i : ℕ => (1 / 2 : ℝ) ^ i * 1 ^ (n - i) * (n.choose i : ℝ))
        (fun i _ => by positivity) hmem
      simpa only [one_pow, mul_one] using hs
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < p), Nat.cast_zero, mul_zero]
      positivity
  rw [one_div_pow, div_mul_eq_mul_div, one_mul] at h
  exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ p)).mp h

private theorem rowSummand_bound {y : ℕ → ℝ} (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (m j : ℕ) :
    rowSummand y m j ≤ (2 : ℝ) ^ (2 * m + 1) * (9 / 16 : ℝ) ^ (j + 1) := by
  unfold rowSummand
  refine (mul_le_of_le_one_right (by positivity) (hy j).2).trans ?_
  refine (mul_le_mul_of_nonneg_right (row_choose_bound (2 * j + 2) (2 * m + 1))
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (2 * j + 2))).trans_eq ?_
  rw [mul_comm _ ((2 : ℝ) ^ (2 * m + 1)), mul_assoc, ← mul_pow,
    show (1 / 2 + 1 : ℝ) * (1 / 2) = 3 / 4 by norm_num,
    show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul,
    show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num]

private theorem rowError_sum (m r : ℕ) :
    HasSum (fun j : ℕ => (2 : ℝ) ^ (2 * m + 1) * (9 / 16 : ℝ) ^ (j + r + 1))
      (rowError m r) := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 16) (by norm_num)
  have hs := hg.mul_left ((2 : ℝ) ^ (2 * m + 1) * (9 / 16 : ℝ) ^ (r + 1))
  rw [show (1 - 9 / 16 : ℝ)⁻¹ = 16 / 7 by norm_num] at hs
  refine hs.congr_fun ?_
  intro j
  rw [show j + r + 1 = r + 1 + j by omega, pow_add _ (r + 1) j, mul_assoc]

theorem rowError_tendsto_zero (m : ℕ) : Tendsto (rowError m) atTop (𝓝 0) := by
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 9 / 16) (by norm_num)
  change Tendsto (fun r => rowError m r) atTop (𝓝 0)
  simpa only [rowError, pow_succ, zero_mul, mul_zero] using
    ((hg.mul_const (9 / 16 : ℝ)).const_mul ((2 : ℝ) ^ (2 * m + 1))).mul_const (16 / 7 : ℝ)

/-- Every half row is equivalent to a family of finite inequalities with
an explicit error tending to zero as the cutoff grows. -/
theorem partial_iff {y : ℕ → ℝ} (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    HalfRow y m ↔ ∀ r : ℕ,
      |partialRow y m r - 1 / (3 : ℝ) ^ (2 * m + 2)| ≤ rowError m r := by
  constructor
  · intro hr r
    have ht : HasSum (fun j => rowSummand y m (j + r))
        (1 / (3 : ℝ) ^ (2 * m + 2) - partialRow y m r) :=
      (hasSum_nat_add_iff' (f := rowSummand y m) r).mpr hr
    rw [abs_sub_comm, ← Real.norm_eq_abs]
    refine ht.norm_le_of_bounded (rowError_sum m r) ?_
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (rowSummand_nonneg hy m (j + r))]
    exact rowSummand_bound hy m (j + r)
  · intro h
    change HasSum (rowSummand y m) (1 / (3 : ℝ) ^ (2 * m + 2))
    apply (hasSum_iff_tendsto_nat_of_nonneg (rowSummand_nonneg hy m) _).mpr
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ (rowError_tendsto_zero m)
    intro r
    rw [Real.norm_eq_abs]
    exact h r

#print axioms rowError_tendsto_zero
#print axioms partial_iff

end Secondgen.Admission.OddURH

end
