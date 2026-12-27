import LihWang.WX02.Spine.Stages
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
§§43.1 and 45.2. Nonnegativity of the initial tilt cost.
The matrix may have zero entries. Only the tilt is strictly positive.
-/

namespace LihWang.WX02
open Finset

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

theorem tilt_row_pos (hA : DS A) {y : Fin n → ℝ} (hy : ∀ j, 0 < y j) (i : Fin n) :
    0 < ∑ j, A i j * y j := by
  by_contra h
  have hrow : (∑ j, A i j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    apply le_of_not_gt
    intro hpos
    apply h
    exact (mul_pos hpos (hy j)).trans_le
      (Finset.single_le_sum (f := fun k => A i k * y k)
        (fun k _ => mul_nonneg (hA.1 i k) (hy k).le) hj)
  rw [hA.2.1 i] at hrow
  exact (not_lt_of_ge hrow) zero_lt_one

/-- Apply log(u) ≤ u − 1 at each ratio to the weighted row mean. -/
theorem tilt_row_log (hA : DS A) {y : Fin n → ℝ} (hy : ∀ j, 0 < y j) (i : Fin n) :
    (∑ j, A i j * Real.log (y j)) ≤ Real.log (∑ j, A i j * y j) := by
  let m := ∑ j, A i j * y j
  have hm : 0 < m := tilt_row_pos hA hy i
  have aux (j : Fin n) :
      A i j * Real.log (y j) - A i j * Real.log m ≤ A i j * y j * m⁻¹ - A i j := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hy j) hm)
    rw [Real.log_div (hy j).ne' hm.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h (hA.1 i j)
    rwa [mul_sub, mul_sub, div_eq_mul_inv, ← mul_assoc, mul_one] at h'
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => aux j)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, hA.2.1 i, one_mul] at hs
  change (∑ j, A i j * Real.log (y j)) - Real.log m ≤ m * m⁻¹ - 1 at hs
  rw [mul_inv_cancel₀ hm.ne', sub_self] at hs
  exact sub_nonpos.mp hs

private theorem tilt_log_prod (s : Finset (Fin n)) {f : Fin n → ℝ}
    (hf : ∀ i, 0 < f i) :
    Real.log (∏ i ∈ s, f i) = ∑ i ∈ s, Real.log (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp : 0 < ∏ j ∈ s, f j := Finset.prod_pos fun j _ => hf j
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.log_mul (hf i).ne' hp.ne', ih]

/-- Column sums cancel the weighted logarithms in the numerator. -/
theorem level_top_nonneg (hn : 0 < n) (hA : DS A) {y : Fin n → ℝ}
    (hy : ∀ i, 0 < y i) : 0 ≤ level A y n := by
  let m : Fin n → ℝ := fun i => ∑ j, A i j * y j
  have hm : ∀ i, 0 < m i := tilt_row_pos hA hy
  have hp : 0 < ∏ i, m i := Finset.prod_pos fun i _ => hm i
  have hq : 0 < ∏ j, y j := Finset.prod_pos fun j _ => hy j
  rw [level_top A y hn hy]
  change 0 ≤ Real.log ((∏ i, m i) / ∏ j, y j)
  rw [Real.log_div hp.ne' hq.ne', tilt_log_prod univ hm, tilt_log_prod univ hy]
  apply sub_nonneg.mpr
  calc
    _ = ∑ i, ∑ j, A i j * Real.log (y j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← Finset.sum_mul, hA.2.2 j, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => tilt_row_log hA hy i)

/-- The retained-stage criterion in §45.2 needs no additional tilt bound. -/
theorem Stages.of_mass (S : Stages A) (hn : 0 < n) (hA : DS A)
    {keep : Finset ℕ} {T : ℕ → ℝ}
    (hsub : keep ⊆ range (n + 1))
    (hret : ∀ r ∈ keep, 85/100 * T r ≤ S.weight r)
    (hmass : 8/10 * variance A ≤ ∑ r ∈ keep, T r) :
    34/100 * variance A ≤ S.value :=
  energy_floor_of_mass (level_top_nonneg hn hA S.tilt_pos) S.nonneg hsub hret hmass

end LihWang.WX02
