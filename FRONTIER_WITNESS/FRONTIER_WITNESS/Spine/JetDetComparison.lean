import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A determinant comparison by one-dimensional monotonicity in each row.
No integral representation or positivity postulate for the exponential kernel is used. -/
noncomputable section

namespace FrontierWitness.Jet

open Matrix Set

variable {n : ℕ}

private def rowFunctional (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => (A.updateRow i u).det
      map_add' := Matrix.det_updateRow_add A i
      map_smul' := fun c u => Matrix.det_updateRow_smul A i c u }
  LinearMap.toContinuousLinearMap f

private theorem compare_one_row (u v : (Fin n → ℝ) →L[ℝ] ℝ)
    (f f' g g' : ℝ → Fin n → ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (c d a b : ℝ) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, c * u (f' t) ≤ d * v (g' t)) :
    c * u (f b - f a) ≤ d * v (g b - g a) := by
  let F : ℝ → ℝ := fun t => d * v (g t) - c * u (f t)
  have hd (t : ℝ) : HasDerivAt F (d * v (g' t) - c * u (f' t)) t :=
    ((v.hasFDerivAt.comp_hasDerivAt t (hg t)).const_mul d).sub
      ((u.hasFDerivAt.comp_hasDerivAt t (hf t)).const_mul c)
  have hm : MonotoneOn F (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd t).deriv]
    exact sub_nonneg.mpr (h t (interior_subset ht))
  have hi := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  rw [map_sub, map_sub]
  dsimp only [F] at hi
  linarith only [hi]

/-- At indices from S, use the primitive's increment. Else use the derivative. -/
private def mixed (a b : Fin n → ℝ) (f f' : ℝ → Fin n → ℝ)
    (S : Finset (Fin n)) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => if i ∈ S then f (b i) - f (a i) else f' (x i)

private theorem mixed_update (a b : Fin n → ℝ) (f f' : ℝ → Fin n → ℝ)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (x : Fin n → ℝ) (t : ℝ) :
    mixed a b f f' S (Function.update x i t) =
      (mixed a b f f' S x).updateRow i (f' t) := by
  ext j k
  by_cases h : j = i
  · subst j
    rw [Matrix.updateRow_self]
    simp [mixed, hi]
  · rw [Matrix.updateRow_ne h]
    simp [mixed, h]

private theorem mixed_insert (a b : Fin n → ℝ) (f f' : ℝ → Fin n → ℝ)
    (S : Finset (Fin n)) (i : Fin n) (x : Fin n → ℝ) :
    mixed a b f f' (insert i S) x =
      (mixed a b f f' S x).updateRow i (f (b i) - f (a i)) := by
  ext j k
  by_cases h : j = i
  · subst j
    rw [Matrix.updateRow_self]
    simp [mixed]
  · rw [Matrix.updateRow_ne h]
    simp [mixed, h]

theorem compare_increments (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i)
    (f f' g g' : ℝ → Fin n → ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (c d : ℝ)
    (h : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Icc (a i) (b i)) →
      c * (Matrix.of fun i => f' (x i)).det ≤ d * (Matrix.of fun i => g' (x i)).det) :
    c * (Matrix.of fun i => f (b i) - f (a i)).det ≤
      d * (Matrix.of fun i => g (b i) - g (a i)).det := by
  have aux (S : Finset (Fin n)) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (a i) (b i)) :
      c * (mixed a b f f' S x).det ≤ d * (mixed a b g g' S x).det := by
    induction S using Finset.induction_on generalizing x with
    | empty => simpa [mixed] using h x hx
    | @insert i S hi ih =>
      rw [mixed_insert, mixed_insert]
      refine compare_one_row (rowFunctional (mixed a b f f' S x) i)
        (rowFunctional (mixed a b g g' S x) i) f f' g g' hf hg c d (a i) (b i) (hab i) ?_
      intro t ht
      have hy : ∀ j, Function.update x i t j ∈ Icc (a j) (b j) := by
        intro j
        by_cases hj : j = i
        · subst j
          simpa using ht
        · simpa [hj] using hx j
      have hh := ih (Function.update x i t) hy
      rw [mixed_update a b f f' hi, mixed_update a b g g' hi] at hh
      exact hh
  simpa [mixed] using aux Finset.univ a (fun i => left_mem_Icc.mpr (hab i))

/-- Subtract each predecessor row, starting with the last, then expand at column zero. -/
theorem first_column_one (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : ∀ i, A i 0 = 1) :
    A.det = (Matrix.of fun i j : Fin n => A i.succ j.succ - A i.castSucc j.succ).det := by
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of (Fin.cons (A 0) (fun i : Fin n => A i.succ - A i.castSucc))
  have hz (j) : B 0 j = A 0 j := by simp [B]
  have hs (i : Fin n) (j) : B i.succ j = A i.succ j - A i.castSucc j := by simp [B]
  have he : A.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
      (fun j => (hz j).symm) ?_
    intro i j
    rw [hs, one_mul, sub_add_cancel]
  have hsub : B.submatrix Fin.succ Fin.succ =
      Matrix.of (fun i j : Fin n => A i.succ j.succ - A i.castSucc j.succ) := by
    ext i j
    exact hs i _
  rw [he, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [hs, hz, h, Fin.succAbove_zero, hsub]

end FrontierWitness.Jet
end
