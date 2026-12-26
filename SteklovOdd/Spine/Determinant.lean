import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Units
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-! The moving sector moment matrix for an odd Steklov index. -/

namespace SteklovOdd

/-- Opposite endpoint determinants force a nonzero right kernel at a common
parameter. Either orientation is allowed, as are singular endpoints. -/
theorem exists_kernel_of_det_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (hab : a ≤ b) (A : ℝ → Matrix ι ι ℝ)
    (hA : ContinuousOn A (Set.Icc a b)) (hend : (A b).det = -(A a).det) :
    ∃ t ∈ Set.Icc a b, ∃ v : ι → ℝ, v ≠ 0 ∧ (A t).mulVec v = 0 := by
  have hc : Continuous (fun M : Matrix ι ι ℝ => M.det) :=
    Continuous.matrix_det (A := fun M : Matrix ι ι ℝ => M) continuous_id
  have hd : ContinuousOn (fun t => (A t).det) (Set.Icc a b) :=
    hc.comp_continuousOn hA
  have hz : (0 : ℝ) ∈ (fun t => (A t).det) '' Set.Icc a b := by
    rcases le_total (A a).det 0 with h | h
    · have h' : 0 ≤ (A b).det := by
        rw [hend]
        exact neg_nonneg.mpr h
      exact intermediate_value_Icc hab hd ⟨h, h'⟩
    · have h' : (A b).det ≤ 0 := by
        rw [hend]
        exact neg_nonpos.mpr h
      exact intermediate_value_Icc' hab hd ⟨h', h⟩
  obtain ⟨t, ht, hzero⟩ := hz
  exact ⟨t, ht, Matrix.exists_mulVec_eq_zero_iff.mpr hzero⟩

/-- When the last set of moments is obtained from the first by cycling the
rows, an even number of rows yields a common nontrivial linear combination
whose moment vanishes in every sector. -/
theorem exists_zero_moments_of_row_cycle {m : ℕ} (hm : 1 ≤ m) (he : Even m)
    {a b : ℝ} (hab : a ≤ b) (A : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hA : ContinuousOn A (Set.Icc a b))
    (hcycle : ∀ i j, A b i j = A a (finRotate m i) j) :
    ∃ t ∈ Set.Icc a b, ∃ v : Fin m → ℝ, v ≠ 0 ∧ ∀ i, ∑ j, A t i j * v j = 0 := by
  have hp : A b = (A a).submatrix (finRotate m) id := by
    apply Matrix.ext
    exact hcycle
  have ho : Odd (m - 1) := Nat.Even.sub_odd hm he odd_one
  have hend : (A b).det = -(A a).det := by
    rw [hp, Matrix.det_permute, sign_finRotate, ho.neg_one_pow]
    simp
  obtain ⟨t, ht, v, hv, hAv⟩ := exists_kernel_of_det_neg hab A hA hend
  exact ⟨t, ht, v, hv, fun i => congrFun hAv i⟩

end SteklovOdd
