import MasterPackage.IndependentNormalizedHerglotzEdges_uncompiled
import Mathlib.Analysis.PSeries

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.IndependentFixedHeightKernel

open IndependentPoissonResidueEdges

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
For integer atomic sites the off-diagonal Poisson row is summable, with
uniform row mass at most 2*y^2*sum_{k>=1} k^(-2).
At a sufficiently small fixed positive height this row mass is < 1/2.
This is the quantitative input for one-horizontal-line recovery.
-/

def inverseSquare (n : ℕ) : ℝ := ((n : ℝ)^2)⁻¹

def inverseSquareSum : ℝ := ∑' n : ℕ, inverseSquare n

theorem inverseSquare_nonneg (n : ℕ) : 0 ≤ inverseSquare n := by
  unfold inverseSquare
  positivity

theorem inverseSquare_summable : Summable inverseSquare := by
  exact Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)

theorem inverseSquareSum_nonneg : 0 ≤ inverseSquareSum :=
  tsum_nonneg inverseSquare_nonneg

def offKernel (m n : ℕ) (y : ℝ) : ℝ :=
  if n = m then 0 else poissonKernel m n y

theorem offKernel_nonneg (m n : ℕ) (y : ℝ) : 0 ≤ offKernel m n y := by
  unfold offKernel
  split_ifs
  · exact le_rfl
  · exact poissonKernel_nonneg m n y

theorem poissonKernel_le_left_square {m n : ℕ} (h : n < m) (y : ℝ) :
    poissonKernel m n y ≤ y^2 * inverseSquare (m-n) := by
  have hd : 0 < (m : ℝ) - (n : ℝ) := sub_pos.mpr (by exact_mod_cast h)
  have hsq : 0 < ((m : ℝ)-(n : ℝ))^2 := sq_pos_of_pos hd
  have hden : 0 < ((n : ℝ)-(m : ℝ))^2 + y^2 := by
    nlinarith [sq_nonneg y]
  unfold poissonKernel inverseSquare
  rw [Nat.cast_sub h.le, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (sq_nonneg y) hsq
  nlinarith [sq_nonneg y]

theorem poissonKernel_le_right_square {m n : ℕ} (h : m < n) (y : ℝ) :
    poissonKernel m n y ≤ y^2 * inverseSquare (n-m) := by
  have hd : 0 < (n : ℝ) - (m : ℝ) := sub_pos.mpr (by exact_mod_cast h)
  have hsq : 0 < ((n : ℝ)-(m : ℝ))^2 := sq_pos_of_pos hd
  unfold poissonKernel inverseSquare
  rw [Nat.cast_sub h.le, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (sq_nonneg y) hsq
  linarith [sq_nonneg y]

/-- Every finite selection of sites to the left of m is dominated by
the same full inverse-square series, via the injective distance map. -/
theorem inverseSquare_left_sum_le (s : Finset ℕ) (m : ℕ) :
    (∑ n ∈ s.filter (fun n => n < m), inverseSquare (m-n)) ≤ inverseSquareSum := by
  classical
  have hi : Set.InjOn (fun n : ℕ => m-n) (↑(s.filter (fun n => n < m)) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (show a ∈ s.filter (fun n => n < m) from ha)).2
    have hb' := (Finset.mem_filter.mp (show b ∈ s.filter (fun n => n < m) from hb)).2
    change m-a = m-b at hab
    omega
  calc
    _ = ∑ n ∈ (s.filter (fun n => n < m)).image (fun n => m-n), inverseSquare n :=
      (Finset.sum_image hi).symm
    _ ≤ inverseSquareSum :=
      inverseSquare_summable.sum_le_tsum _ (fun n _ => inverseSquare_nonneg n)

theorem inverseSquare_right_sum_le (s : Finset ℕ) (m : ℕ) :
    (∑ n ∈ s.filter (fun n => m < n), inverseSquare (n-m)) ≤ inverseSquareSum := by
  classical
  have hi : Set.InjOn (fun n : ℕ => n-m) (↑(s.filter (fun n => m < n)) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (show a ∈ s.filter (fun n => m < n) from ha)).2
    have hb' := (Finset.mem_filter.mp (show b ∈ s.filter (fun n => m < n) from hb)).2
    change a-m = b-m at hab
    omega
  calc
    _ = ∑ n ∈ (s.filter (fun n => m < n)).image (fun n => n-m), inverseSquare n :=
      (Finset.sum_image hi).symm
    _ ≤ inverseSquareSum :=
      inverseSquare_summable.sum_le_tsum _ (fun n _ => inverseSquare_nonneg n)

theorem offKernel_finite_row_bound (s : Finset ℕ) (m : ℕ) (y : ℝ) :
    (∑ n ∈ s, offKernel m n y) ≤ 2 * y^2 * inverseSquareSum := by
  classical
  have hpoint (n : ℕ) : offKernel m n y ≤
      y^2 * ((if n < m then inverseSquare (m-n) else 0) +
             (if m < n then inverseSquare (n-m) else 0)) := by
    rcases lt_trichotomy n m with hn | rfl | hn
    · simpa [offKernel, hn.ne, hn, not_lt_of_ge hn.le]
        using poissonKernel_le_left_square hn y
    · simp [offKernel]
    · simpa [offKernel, Ne.symm hn.ne, hn, not_lt_of_ge hn.le]
        using poissonKernel_le_right_square hn y
  calc
    _ ≤ ∑ n ∈ s, y^2 * ((if n < m then inverseSquare (m-n) else 0) +
            (if m < n then inverseSquare (n-m) else 0)) :=
      Finset.sum_le_sum (fun n _ => hpoint n)
    _ = y^2 * ((∑ n ∈ s.filter (fun n => n < m), inverseSquare (m-n)) +
                (∑ n ∈ s.filter (fun n => m < n), inverseSquare (n-m))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
    _ ≤ y^2 * (inverseSquareSum + inverseSquareSum) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (inverseSquare_left_sum_le s m) (inverseSquare_right_sum_le s m))
        (sq_nonneg y)
    _ = _ := by ring

theorem offKernel_summable (m : ℕ) (y : ℝ) :
    Summable (fun n => offKernel m n y) :=
  summable_of_sum_le (offKernel_nonneg m · y) (fun s => offKernel_finite_row_bound s m y)

theorem offKernel_tsum_le (m : ℕ) (y : ℝ) :
    (∑' n, offKernel m n y) ≤ 2*y^2*inverseSquareSum :=
  Real.tsum_le_of_sum_le (offKernel_nonneg m · y)
    (fun s => offKernel_finite_row_bound s m y)

def fixedHeight : ℝ := 1 / (2 * (1 + 2 * inverseSquareSum))

theorem fixedHeight_pos : 0 < fixedHeight := by
  unfold fixedHeight
  apply one_div_pos.mpr
  linarith [inverseSquareSum_nonneg]

theorem fixedHeight_le_half : fixedHeight ≤ 1/2 := by
  unfold fixedHeight
  have hd : 0 < 2 * (1 + 2 * inverseSquareSum) := by
    linarith [inverseSquareSum_nonneg]
  apply (div_le_iff₀ hd).mpr
  linarith [inverseSquareSum_nonneg]

theorem fixedHeight_row_contraction :
    2 * fixedHeight^2 * inverseSquareSum ≤ 1/2 := by
  have hn := inverseSquareSum_nonneg
  have hy := fixedHeight_pos.le
  have hy1 := fixedHeight_le_half
  have hprod : fixedHeight * (2 * (1 + 2 * inverseSquareSum)) = 1 := by
    unfold fixedHeight
    field_simp [show (2 * (1 + 2 * inverseSquareSum)) ≠ 0 by linarith]
  have hA : 2 * fixedHeight * inverseSquareSum ≤ 1/2 := by
    nlinarith
  have hh := mul_le_mul_of_nonneg_right hA hy
  nlinarith

theorem FIXED_HEIGHT_OFF_DIAGONAL_ROW_BOUND (m : ℕ) :
    (∑' n, offKernel m n fixedHeight) ≤ 1/2 :=
  (offKernel_tsum_le m fixedHeight).trans fixedHeight_row_contraction

#print axioms inverseSquare_summable
#print axioms offKernel_finite_row_bound
#print axioms offKernel_tsum_le
#print axioms FIXED_HEIGHT_OFF_DIAGONAL_ROW_BOUND

end MasterPackage.IndependentFixedHeightKernel
