import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A strict lower bound on the smallest singular value in variational form.
The proof bounds cofactors and uses adj(C) C = det(C) I. The estimate
15! ≤ 2^41 even leaves thirteen spare bits over the requested bound.
-/

noncomputable section
namespace FrontierWitness

open scoped Matrix

/-- A single lower bound, strictly greater than 2⁻⁵³⁹, works on every vector.
The square roots specify Euclidean norms explicitly. -/
def SigmaBound (C : Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  ∃ c : ℝ, (1 : ℝ) / 2^539 < c ∧ ∀ x : Fin 16 → ℝ,
    c * Real.sqrt (∑ i, (x i)^2) ≤ Real.sqrt (∑ i, ((C *ᵥ x) i)^2)

private theorem minor_det_bound (D : Matrix (Fin 15) (Fin 15) ℝ)
    (hD : ∀ i j, |D i j| ≤ 1) : |D.det| ≤ (2 : ℝ)^41 := by
  classical
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset (Equiv.Perm (Fin 15)))).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin 15), (1 : ℝ) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul,
        Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hD (σ i) i)
    _ = (Nat.factorial 15 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    _ ≤ (2 : ℝ)^41 := by
      have hfac : Nat.factorial 15 = 1307674368000 := by decide
      rw [hfac]
      norm_num

private theorem cofactor_bound (C : Matrix (Fin 16) (Fin 16) ℝ)
    (hc : ∀ i j, |C i j| ≤ 1) (i j : Fin 16) :
    |C.adjugate i j| ≤ (2 : ℝ)^41 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix (n := 15) C i j,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact minor_det_bound (C.submatrix j.succAbove i.succAbove)
    (fun u v => hc (j.succAbove u) (i.succAbove v))

private theorem adjugate_row_bound (C : Matrix (Fin 16) (Fin 16) ℝ)
    (hc : ∀ i j, |C i j| ≤ 1) (x : Fin 16 → ℝ) (i : Fin 16) :
    |C.det| * |x i| ≤ 16 * (2^41 * Real.sqrt (∑ j, ((C *ᵥ x) j)^2)) := by
  have he : C.adjugate *ᵥ (C *ᵥ x) = C.det • x := by
    rw [Matrix.mulVec_mulVec x C.adjugate C, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hcoord (j : Fin 16) : |(C *ᵥ x) j| ≤ Real.sqrt (∑ l, ((C *ᵥ x) l)^2) :=
    Real.abs_le_sqrt (Finset.single_le_sum (f := fun l => ((C *ᵥ x) l)^2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ j))
  calc
    |C.det| * |x i| = |(C.det • x) i| := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    _ = |∑ j, C.adjugate i j * (C *ᵥ x) j| := by
      rw [← he, Matrix.mulVec_apply_eq_sum C.adjugate (C *ᵥ x) i]
    _ ≤ ∑ j, |C.adjugate i j * (C *ᵥ x) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 16, (2:ℝ)^41 * Real.sqrt (∑ l, ((C *ᵥ x) l)^2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul (cofactor_bound C hc i j) (hcoord j)
        (abs_nonneg _) (by norm_num)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- An explicit uniform lower Euclidean gain for the centered derivative matrix. -/
theorem sigma_explicit (C : Matrix (Fin 16) (Fin 16) ℝ)
    (hc : ∀ i j, |C i j| ≤ 1) (hd : (1 : ℝ)/2^479 < |C.det|)
    (x : Fin 16 → ℝ) :
    ((1 : ℝ)/2^526) * Real.sqrt (∑ i, (x i)^2) ≤
      Real.sqrt (∑ i, ((C *ᵥ x) i)^2) := by
  let y := Real.sqrt (∑ i, ((C *ᵥ x) i)^2)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hx (i : Fin 16) : |x i| ≤ (2 : ℝ)^524 * y := by
    have h := (mul_le_mul_of_nonneg_right hd.le (abs_nonneg (x i))).trans
      (adjugate_row_bound C hc x i)
    rw [div_mul_eq_mul_div₀, one_mul, div_le_iff₀ (by norm_num : 0 < (2 : ℝ)^479)] at h
    calc
      |x i| ≤ (16 * (2^41 * y)) * 2^479 := h
      _ = (2 : ℝ)^524 * y := by
        rw [← mul_assoc (16 : ℝ) (2^41) y, show (16 : ℝ) * 2^41 = 2^45 by norm_num,
          mul_right_comm ((2 : ℝ)^45) y (2^479), ← pow_add]
  have hs : (∑ i, (x i)^2) ≤ ((2 : ℝ)^526 * y)^2 := by
    calc
      _ ≤ ∑ _i : Fin 16, ((2 : ℝ)^524 * y)^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x i)) (hx i) 2
      _ = ((2 : ℝ)^526 * y)^2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, show (16 : ℝ) = (2^2)^2 by norm_num,
          ← mul_pow, ← mul_assoc ((2 : ℝ)^2) (2^524) y, ← pow_add]
  rw [div_mul_eq_mul_div₀, one_mul, div_le_iff₀ (by norm_num : 0 < (2 : ℝ)^526),
    mul_comm _ ((2 : ℝ)^526)]
  exact (Real.sqrt_le_left (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)^526) hy)).mpr hs

theorem sigma_of_det (C : Matrix (Fin 16) (Fin 16) ℝ)
    (hc : ∀ i j, |C i j| ≤ 1) (hd : (1 : ℝ)/2^479 < |C.det|) : SigmaBound C :=
  ⟨(1 : ℝ)/2^526,
    one_div_lt_one_div_of_lt (pow_pos (by norm_num : (0 : ℝ) < 2) 526)
      (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by decide : (526 : ℕ) < 539)),
    sigma_explicit C hc hd⟩

/-- The centered coefficient energy is controlled by the 16 readings. -/
theorem energy_of_det (C : Matrix (Fin 16) (Fin 16) ℝ)
    (hc : ∀ i j, |C i j| ≤ 1) (hd : (1 : ℝ)/2^479 < |C.det|)
    (x : Fin 16 → ℝ) :
    ((1 : ℝ)/2^1052) * (∑ i, (x i)^2) ≤ ∑ i, ((C *ᵥ x) i)^2 := by
  have hx : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy : 0 ≤ ∑ i, ((C *ᵥ x) i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := pow_le_pow_left₀
    (mul_nonneg (by norm_num : 0 ≤ (1 : ℝ)/2^526) (Real.sqrt_nonneg (∑ i, (x i)^2)))
    (sigma_explicit C hc hd x) 2
  have he : ((1 : ℝ)/2^526)^2 = (1 : ℝ)/2^1052 := by
    rw [div_pow, one_pow, ← pow_mul]
  rw [mul_pow, he, Real.sq_sqrt hx, Real.sq_sqrt hy] at h
  exact h

/-- In particular, two coefficient vectors with the same readings agree. -/
theorem injective_of_det (C : Matrix (Fin 16) (Fin 16) ℝ)
    (hd : (1 : ℝ)/2^479 < |C.det|) : Function.Injective C.mulVec := by
  intro x y hxy
  have h : C.adjugate *ᵥ (C *ᵥ x) = C.adjugate *ᵥ (C *ᵥ y) :=
    congrArg (fun z => C.adjugate *ᵥ z) hxy
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h
  have hne : C.det ≠ 0 :=
    abs_pos.mp ((by norm_num : 0 < (1 : ℝ)/2^479).trans hd)
  funext i
  apply mul_left_cancel₀ hne
  simpa only [Pi.smul_apply, smul_eq_mul] using congrFun h i

end FrontierWitness
end
