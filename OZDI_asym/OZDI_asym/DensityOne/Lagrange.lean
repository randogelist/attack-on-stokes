import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coefficient control for interpolation on separated real nodes. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Polynomial

private theorem lagrange_factor_bound {s x y B : ℝ} (hs : 1 ≤ s) (hy : 0 ≤ y)
    (hy' : y ≤ s) (hsep : 1 / s ≤ |x - y|) {p : Polynomial ℝ}
    (hB : 0 ≤ B) (hp : ∀ k, |p.coeff k| ≤ B) (l : ℕ) :
    |(Lagrange.basisDivisor x y * p).coeff l| ≤ s * (1 + s) * B := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hinv : |(x - y)⁻¹| ≤ s := by
    rw [abs_inv, ← one_div]
    apply (div_le_iff₀ ((one_div_pos.mpr hs0).trans_le hsep)).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hs0).mp hsep
  have hX : |(X * p).coeff l| ≤ B := by
    cases l with
    | zero => rw [coeff_X_mul_zero, abs_zero]; exact hB
    | succ k => rw [coeff_X_mul]; exact hp k
  have hC : |y * p.coeff l| ≤ s * B := by
    rw [abs_mul, abs_of_nonneg hy]
    exact mul_le_mul hy' (hp l) (abs_nonneg _) hs0.le
  rw [Lagrange.basisDivisor, mul_assoc, sub_mul, coeff_C_mul, coeff_sub, coeff_C_mul, abs_mul]
  have hd : |(X * p).coeff l - y * p.coeff l| ≤ B + s * B := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add hX hC
  calc
    _ ≤ s * (B + s * B) := mul_le_mul hinv hd (abs_nonneg _) hs0.le
    _ = _ := by ring

private theorem lagrange_product_bound {s : ℝ} (hs : 1 ≤ s) (x : ℝ) (T : Finset ℝ)
    (hT : ∀ y ∈ T, 0 ≤ y ∧ y ≤ s ∧ 1 / s ≤ |x - y|) :
    ∀ l, |(∏ y ∈ T, Lagrange.basisDivisor x y).coeff l| ≤ (s * (1 + s)) ^ T.card := by
  classical
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  induction T using Finset.induction_on with
  | empty =>
    intro l
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split <;> norm_num
  | @insert y T hy ih =>
    rw [Finset.prod_insert hy, Finset.card_insert_of_notMem hy, pow_succ']
    obtain ⟨h0, h1, h2⟩ := hT y (Finset.mem_insert_self _ _)
    exact lagrange_factor_bound hs h0 h1 h2 (by positivity)
      (ih fun z hz => hT z (Finset.mem_insert_of_mem hz))

private theorem lagrange_exp_bound {s : ℕ} (hs : 8 ≤ s) :
    (s : ℝ) * ((s : ℝ) * (1 + (s : ℝ))) ^ s ≤ Real.exp ((s : ℝ) ^ 4) := by
  have hs8 : (8 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h1 : (1 : ℝ) + s ≤ Real.exp s := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h0 : (s : ℝ) ≤ Real.exp s := by linarith only [h1]
  have hbase : (s : ℝ) * (1 + (s : ℝ)) ≤ Real.exp (2 * (s : ℝ)) := by
    rw [two_mul, Real.exp_add]
    exact mul_le_mul h0 h1 (by positivity) (Real.exp_pos _).le
  have hsq : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hs8, sq_nonneg ((s : ℝ) - 1)]
  have h3 : (3 : ℝ) ≤ (s : ℝ) ^ 2 := by linarith only [hs8, hsq]
  calc
    _ ≤ Real.exp s * Real.exp (2 * (s : ℝ)) ^ s :=
      mul_le_mul h0 (pow_le_pow_left₀ (by positivity) hbase s) (by positivity)
        (Real.exp_pos _).le
    _ = Real.exp ((s : ℝ) + (s : ℝ) * (2 * (s : ℝ))) := by
      rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_monotone
      nlinarith only [hsq, mul_le_mul_of_nonneg_right h3 (sq_nonneg (s : ℝ))]

/-- Interpolate the samples while bounding every ordinary coefficient.
The empty sample is allowed and gives the zero polynomial. -/
theorem interpolate_bound {s : ℕ} (hs : 8 ≤ s) (Z : Finset ℝ) (hz : Z.card ≤ s)
    (hlo : ∀ x ∈ Z, 0 ≤ x) (hhi : ∀ x ∈ Z, x ≤ (s : ℝ))
    (hsep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 1 / (s : ℝ) ≤ |x - y|)
    {δ : ℝ} (hd : 0 ≤ δ) (F : ℝ → ℝ) (hf : ∀ x ∈ Z, |F x| ≤ δ) :
    ∃ g : Polynomial ℝ, (∀ x ∈ Z, g.eval x = F x) ∧ g.natDegree ≤ s ∧
      ∀ l, |g.coeff l| ≤ δ * Real.exp ((s : ℝ) ^ 4) := by
  classical
  have hinj : Set.InjOn (id : ℝ → ℝ) (Z : Set ℝ) := Function.injective_id.injOn
  refine ⟨Lagrange.interpolate Z id F, ?_, ?_, ?_⟩
  · intro x hx
    exact Lagrange.eval_interpolate_at_node F hinj hx
  · have hdeg : (Lagrange.interpolate Z id F).natDegree ≤ Z.card - 1 :=
      natDegree_le_of_degree_le (Lagrange.degree_interpolate_le F hinj)
    exact hdeg.trans ((Nat.sub_le _ _).trans hz)
  · intro l
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr (by omega)
    let M := (s : ℝ) * (1 + (s : ℝ))
    have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hs1 (by linarith only [hs1])
    have hb (x : ℝ) (hx : x ∈ Z) : |(Lagrange.basis Z id x).coeff l| ≤ M ^ s := by
      have hnodes : ∀ y ∈ Z.erase x, 0 ≤ y ∧ y ≤ (s : ℝ) ∧ 1 / (s : ℝ) ≤ |x - y| := by
        intro y hy
        obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
        exact ⟨hlo y hy', hhi y hy', hsep x hx y hy' hne.symm⟩
      exact (lagrange_product_bound hs1 x _ hnodes l).trans
        (pow_le_pow_right₀ hM ((Finset.card_erase_le).trans hz))
    rw [Lagrange.interpolate_apply, finsetSum_coeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ Z, δ * M ^ s := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [coeff_C_mul, abs_mul]
        exact mul_le_mul (hf x hx) (hb x hx) (abs_nonneg _) hd
      _ = (Z.card : ℝ) * (δ * M ^ s) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s : ℝ) * (δ * M ^ s) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz)
          (mul_nonneg hd (pow_nonneg (zero_le_one.trans hM) _))
      _ = δ * ((s : ℝ) * M ^ s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (lagrange_exp_bound hs) hd

end Secondgen.Admission.OZDIAsym.DensityOne

end
