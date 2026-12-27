import LihWang.WX02.Spine.ComparisonStable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Splits

/-!
The actual one-column polynomials split over ℝ.  We first identify the
polynomial matrix by evaluation on the real axis.  Its complex evaluation
then uses the repeated-column nonvanishing theorem.  The normalization by
r! is kept in the polynomial identity throughout.
-/

noncomputable section
namespace LihWang.WX02
namespace Stable
open Finset Polynomial
open scoped ComplexConjugate

private def poly (r : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ range (r+1), C (a k) * Polynomial.X ^ k

private theorem poly_eval (r : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (poly r a).eval t = tiltMass r a t := by
  simp only [poly, tiltMass, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

private theorem poly_degree (r : ℕ) (a : ℕ → ℝ) (ha : 0 < a r) :
    (poly r a).natDegree = r := by
  unfold poly
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hk))
  · rw [finsetSum_coeff, sum_eq_single_of_mem r (mem_range.mpr (Nat.lt_succ_self r))]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
      exact ha.ne'
    · intro k _ hne
      rw [coeff_C_mul_X_pow, if_neg (Ne.symm hne)]

private theorem poly_complex (r : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    ((poly r a).map Complex.ofRealHom).eval z =
      ∑ k ∈ range (r+1), (a k : ℂ) * z ^ k := by
  simp only [poly, eval_map, eval₂_finsetSum, eval₂_mul, eval₂_C,
    Complex.ofRealHom_eq_coe, eval₂_pow, eval₂_X]

private theorem factors (s : Multiset ℝ) :
    ∃ d : ℕ → ℝ, ∀ t : ℝ, (s.map (fun x => t - x)).prod =
      ∏ i ∈ range s.card, (d i + t) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @cons a s ih =>
    obtain ⟨d,hd⟩ := ih
    let e := fun i : ℕ => if i = s.card then -a else d i
    refine ⟨e, ?_⟩
    intro t
    have h : (∏ i ∈ range s.card, (e i + t)) = ∏ i ∈ range s.card, (d i + t) := by
      refine prod_congr rfl ?_
      intro i hi
      rw [show e i = d i from if_neg (mem_range.mp hi).ne]
    rw [Multiset.map_cons, Multiset.prod_cons, hd t, Multiset.card_cons,
      prod_range_succ, h, show e s.card = -a from if_pos rfl]
    ring

private theorem split_of_upper (r : ℕ) (a : ℕ → ℝ) (ha : 0 < a r)
    (hu : ∀ z : ℂ, 0 < z.im → ((poly r a).map Complex.ofRealHom).eval z ≠ 0) :
    RealStageSplit r a := by
  have hs : (poly r a).Splits := by
    refine Polynomial.Splits.of_splits_map_of_injective (i := Complex.ofRealHom)
      Complex.ofReal_injective (IsAlgClosed.splits _) ?_
    intro z hz
    have h : ((poly r a).map Complex.ofRealHom).eval z = 0 := isRoot_of_mem_roots hz
    have hm : z.im = 0 := by
      rcases lt_trichotomy z.im 0 with hneg | he | hpos
      · exfalso
        apply hu (conj z) (by rw [Complex.conj_im]; exact neg_pos.mpr hneg)
        rw [poly_complex] at h ⊢
        have hc := congrArg (fun w : ℂ => conj w) h
        simpa only [map_sum, map_mul, map_pow, Complex.conj_ofReal, map_zero] using hc
      · exact he
      · exact (hu z hpos h).elim
    refine ⟨z.re, ?_⟩
    apply Complex.ext
    · rfl
    · exact hm.symm
  obtain ⟨d,hd⟩ := factors (poly r a).roots
  have hcard := (hs.natDegree_eq_card_roots).symm.trans (poly_degree r a ha)
  refine ⟨(poly r a).leadingCoeff,d,?_⟩
  intro t
  rw [← poly_eval, hs.eval_eq_prod_roots, hd t, hcard]

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (y : Fin n → ℝ)

private def base (i : Fin n) : ℝ :=
  ∑ k : Fin n, if k.val < j.val then A i k * y k else 0

private def pencil : Matrix (Fin n) (Fin n) (ℝ[X]) :=
  fun i l => if l ∈ Iic j then
    C (base A j y i) + C (A i j) * Polynomial.X else C (A i l)

private theorem update_sum (t : ℝ) (i : Fin n) :
    (∑ k : Fin n, if k.val < j.val + 1 then A i k * Function.update y j t k else 0) =
      base A j y i + A i j * t := by
  have h (k : Fin n) :
      (if k.val < j.val + 1 then A i k * Function.update y j t k else 0) =
        (if k.val < j.val then A i k * y k else 0) +
        (if k = j then A i j * t else 0) := by
    by_cases hkj : k = j
    · subst k
      simp
    · have hne : k.val ≠ j.val := fun he => hkj (Fin.ext he)
      rw [if_neg hkj, add_zero, Function.update_of_ne hkj]
      by_cases hk : k.val < j.val
      · rw [if_pos (by omega : k.val < j.val + 1), if_pos hk]
      · rw [if_neg (by omega : ¬ k.val < j.val + 1), if_neg hk]
  have hs : (∑ k : Fin n, if k = j then A i j * t else 0) = A i j * t := by
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · rw [if_pos rfl]
    · intro k _ hk
      exact if_neg hk
  simp only [h, sum_add_distrib, hs, base]

private theorem pencil_real (t : ℝ) :
    (pencil A j y).permanent.eval t =
      (extracted A (Function.update y j t) (j.val+1)).permanent := by
  unfold Matrix.permanent
  rw [eval_finsetSum]
  refine sum_congr rfl ?_
  intro σ _
  rw [eval_prod]
  refine prod_congr rfl ?_
  intro l _
  have h : l ∈ Iic j ↔ l.val < j.val + 1 := by
    rw [mem_Iic]
    exact (Nat.lt_succ_iff).symm
  unfold pencil extracted
  by_cases hl : l ∈ Iic j
  · rw [if_pos hl, if_pos (h.mp hl), eval_add, eval_mul, eval_C, eval_C, eval_X]
    exact (update_sum A j y t (σ l)).symm
  · rw [if_neg hl, if_neg (mt h.mpr hl), eval_C]

private theorem pencil_identity (hp : Positive A) :
    (pencil A j y).permanent = C ((j.val + 1).factorial : ℝ) *
      poly (j.val+1) (stageCoeff A j y) := by
  apply Polynomial.funext
  intro t
  have hc : stageCoeff A j y = stageCoeff A j (Function.update y j t) := by
    refine (matrixStagePolynomials hp).depends j y (Function.update y j t) ?_
    intro k hk
    have hne : k ≠ j := by intro h; subst k; omega
    exact (Function.update_of_ne hne t y).symm
  have H := stageCoeff_eval A j (Function.update y j t)
  rw [Function.update_self] at H
  have hf : 0 < ((j.val + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [pencil_real, eval_mul, eval_C, poly_eval, hc, H,
    mul_comm ((j.val + 1).factorial : ℝ), div_mul_cancel₀ _ hf.ne']

private theorem pencil_complex (z : ℂ) :
    (pencil A j y).permanent.eval₂ Complex.ofRealHom z =
      (stack A (Iic j) (fun i => (base A j y i : ℂ) + (A i j : ℂ) * z)).permanent := by
  unfold Matrix.permanent
  rw [eval₂_finsetSum]
  refine sum_congr rfl ?_
  intro σ _
  rw [eval₂_finsetProd]
  refine prod_congr rfl ?_
  intro l _
  unfold pencil stack
  split_ifs <;> simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, Complex.ofRealHom_eq_coe]

theorem stage_split (hp : Positive A) (hj : 0 < j.val) (hy : ∀ i, 0 < y i) :
    RealStageSplit (j.val+1) (stageCoeff A j y) := by
  refine split_of_upper _ _ (stageCoeff_pos j y hp hj hy _ le_rfl) ?_
  intro z hz hzero
  have hu : Upper (fun i => (base A j y i : ℂ) + (A i j : ℂ) * z) := by
    intro i
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    exact mul_pos (hp i j) hz
  apply stack_stable A (Iic j) hp _ hu
  rw [eval_map] at hzero
  rw [← pencil_complex, pencil_identity A j y hp, eval₂_mul, hzero, mul_zero]

end Stable

theorem positive_extraction {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hp : Positive A) :
    Nonempty (Extraction A) := by
  exact extraction_of_real_split hp (fun j y hj hy => Stable.stage_split A j y hp hj hy)

end LihWang.WX02
end
