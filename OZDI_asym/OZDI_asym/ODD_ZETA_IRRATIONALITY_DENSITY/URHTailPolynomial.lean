import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMoments
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# Removing a finite initial segment from an even series

The discarded terms form an entire polynomial. Its growth bound uses only
the sum of the norms of the discarded coefficients.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

def headPoly (a : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, a j * z ^ (2 * j + 2)

theorem headPoly_diff (a : ℕ → ℂ) (N : ℕ) : Differentiable ℂ (headPoly a N) := by
  refine Differentiable.fun_sum (u := Finset.range N)
    (A := fun j (z : ℂ) => a j * z ^ (2 * j + 2)) ?_
  intro j _
  have h : Differentiable ℂ (fun z : ℂ => z ^ (2 * j + 2)) :=
    differentiable_pow _
  exact h.const_mul (a j)

theorem headPoly_growth (a : ℕ → ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖headPoly a N z‖ ≤ C * (1 + ‖z‖) ^ (2 * N + 2) := by
  refine ⟨∑ j ∈ Finset.range N, ‖a j‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro z
  rw [headPoly, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  have hjN := Finset.mem_range.mp hj
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc
    ‖z‖ ^ (2 * j + 2) ≤ (1 + ‖z‖) ^ (2 * j + 2) :=
      pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _
    _ ≤ (1 + ‖z‖) ^ (2 * N + 2) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)

theorem headPoly_zero (a : ℕ → ℂ) (N : ℕ) : headPoly a N 0 = 0 := by
  unfold headPoly
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [zero_pow (show 2 * j + 2 ≠ 0 by omega), mul_zero]

theorem headPoly_sub {a d : ℕ → ℂ} {B : ℝ} (hb : ∀ j, ‖d j‖ ≤ B)
    {N : ℕ} (ha : ∀ j, N ≤ j → a j = 0) {z : ℂ} (hz : ‖z‖ < 3 / 5) :
    (∑' j : ℕ, (d j - a j) * z ^ (2 * j + 2)) =
      (∑' j : ℕ, d j * z ^ (2 * j + 2)) - headPoly a N z := by
  have hr : ‖z‖ < 1 := hz.trans (by norm_num)
  have hgeo : Summable (fun j : ℕ => B * ‖z‖ ^ j) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hr).mul_left B
  have hd : Summable (fun j : ℕ => d j * z ^ (2 * j + 2)) := by
    refine Summable.of_norm_bounded hgeo ?_
    intro j
    rw [norm_mul, norm_pow]
    have he : j ≤ 2 * j + 2 := by omega
    exact mul_le_mul (hb j) (pow_le_pow_of_le_one (norm_nonneg z) hr.le he)
      (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hb j))
  have hs : HasSum (fun j : ℕ => a j * z ^ (2 * j + 2)) (headPoly a N z) := by
    unfold headPoly
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range N) ?_
    intro j hj
    have hNj : N ≤ j := not_lt.mp fun h => hj (Finset.mem_range.mpr h)
    rw [ha j hNj, zero_mul]
  have ht : HasSum (fun j : ℕ => (d j - a j) * z ^ (2 * j + 2))
      ((∑' j : ℕ, d j * z ^ (2 * j + 2)) - headPoly a N z) := by
    refine (hd.hasSum.sub hs).congr_fun ?_
    intro j
    exact sub_mul (d j) (a j) (z ^ (2 * j + 2))
  exact ht.tsum_eq

#print axioms headPoly_diff
#print axioms headPoly_growth
#print axioms headPoly_zero
#print axioms headPoly_sub

end Secondgen.Admission.OddURH

end
