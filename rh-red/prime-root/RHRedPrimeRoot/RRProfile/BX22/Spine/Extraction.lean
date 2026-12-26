import Mathlib

/-!
R05 BX22.  The finite change of basis is over the real numbers.
The nodes and the spectral weights need not be real or positive.
The input matrix is arbitrary with invertible determinant. Its analytic
identification with the SOLOBOLO kernel is a separate step.
-/

set_option autoImplicit false

noncomputable section

namespace RHRedPrimeRoot.RRProfile.BX22

def cheb (w : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 2 * w - 1
  | n + 2 => 2 * (2 * w - 1) * cheb w (n + 1) - cheb w n

theorem fold_relation (z : ℂ) (ha : z + 1 ≠ 0) (hb : z - 1 ≠ 0)
    (hc : 1 - z ^ 2 ≠ 0) :
    2 * (1 - 4 * (1 / (1 - z ^ 2)) * (1 - 1 / (1 - z ^ 2))) - 1 =
      (((z + 1) / (z - 1)) ^ 2 + (((z + 1) / (z - 1)) ^ 2)⁻¹) / 2 := by
  field_simp [ha, hb, hc] <;> ring

private theorem powers_step (v : ℂ) (hv : v ≠ 0) (n : ℕ) :
    v ^ (n + 2) + (v⁻¹) ^ (n + 2) =
      (v + v⁻¹) * (v ^ (n + 1) + (v⁻¹) ^ (n + 1)) - (v ^ n + (v⁻¹) ^ n) := by
  calc
    _ = (v + v⁻¹) * (v ^ (n + 1) + (v⁻¹) ^ (n + 1)) -
        (v * v⁻¹) * (v ^ n + (v⁻¹) ^ n) := by
          simp only [pow_succ]
          ring
    _ = _ := by rw [mul_inv_cancel₀ hv, one_mul]

theorem cheb_fold (w v : ℂ) (hv : v ≠ 0) (hw : 2 * w - 1 = (v + v⁻¹) / 2)
    (n : ℕ) : 2 * cheb w n = v ^ n + (v⁻¹) ^ n := by
  have two : 2 * (2 * w - 1) = v + v⁻¹ := by
    rw [hw]
    ring
  have pair (k : ℕ) : 2 * cheb w k = v ^ k + (v⁻¹) ^ k ∧
      2 * cheb w (k + 1) = v ^ (k + 1) + (v⁻¹) ^ (k + 1) := by
    induction k with
    | zero =>
        constructor
        · norm_num [cheb]
        · change 2 * cheb w 1 = v ^ 1 + (v⁻¹) ^ 1
          simpa only [cheb, pow_one] using two
    | succ k ih =>
        refine ⟨ih.2, ?_⟩
        change 2 * cheb w (k + 2) = v ^ (k + 2) + (v⁻¹) ^ (k + 2)
        rw [cheb, powers_step v hv k, ← ih.2, ← ih.1, ← two]
        ring
  exact (pair n).1

open Polynomial
open scoped Matrix

/-- Shifted Chebyshev polynomial, with the coefficient field kept real. -/
def shifted : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => C 2 * X - 1
  | n + 2 => C 2 * (C 2 * X - 1) * shifted (n + 1) - shifted n

private theorem linear_degree : (C (2 : ℝ) * X - 1).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    simp
  · simp

theorem shifted_degree (n : ℕ) : (shifted n).natDegree ≤ n := by
  have pair (k : ℕ) :
      (shifted k).natDegree ≤ k ∧ (shifted (k + 1)).natDegree ≤ k + 1 := by
    induction k with
    | zero =>
        constructor
        · simp [shifted]
        · exact linear_degree
    | succ k ih =>
        refine ⟨ih.2, ?_⟩
        change (shifted (k + 2)).natDegree ≤ k + 2
        rw [shifted]
        refine (natDegree_sub_le _ _).trans (max_le ?_ (ih.1.trans (by omega)))
        refine natDegree_mul_le.trans ?_
        have h : (C (2 : ℝ) * (C 2 * X - 1)).natDegree ≤ 1 := by
          refine natDegree_mul_le.trans ?_
          simpa only [natDegree_C, zero_add] using linear_degree
        exact (Nat.add_le_add h ih.2).trans (by omega)
  exact (pair n).1

theorem shifted_eval (w : ℂ) (n : ℕ) :
    (shifted n).eval₂ Complex.ofRealHom w = cheb w n := by
  have pair (k : ℕ) :
      (shifted k).eval₂ Complex.ofRealHom w = cheb w k ∧
      (shifted (k + 1)).eval₂ Complex.ofRealHom w = cheb w (k + 1) := by
    induction k with
    | zero =>
        constructor <;> simp [shifted, cheb, eval₂_mul, eval₂_sub]
    | succ k ih =>
        refine ⟨ih.2, ?_⟩
        change (shifted (k + 2)).eval₂ Complex.ofRealHom w = cheb w (k + 2)
        rw [shifted, cheb]
        simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_one, ih.1, ih.2,
          map_ofNat]
  exact (pair n).1

def coeffColumn (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (shifted n).coeff j.val

theorem coeffColumn_eval (w : ℂ) (n : ℕ) :
    ∑ j : Fin (n + 1), (coeffColumn n j : ℂ) * w ^ j.val = cheb w n := by
  rw [← shifted_eval w n, eval₂_eq_sum_range' Complex.ofRealHom
    (Nat.lt_succ_of_le (shifted_degree n)) w]
  exact (Finset.sum_range
    (fun j => (((shifted n).coeff j : ℝ) : ℂ) * w ^ j)).symm

/-- The finite left inverse cancels a transposed mixing matrix. -/
theorem cancel_mixing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : IsUnit U.det) (d : ι → ℝ)
    (a A : ι → ℂ) (hmix : ∀ k, A k = ∑ j, (U j k : ℂ) * a j) :
    ∑ k, ((U⁻¹ *ᵥ d) k : ℂ) * A k = ∑ j, (d j : ℂ) * a j := by
  have hsol (j : ι) : ∑ k, U j k * (U⁻¹ *ᵥ d) k = d j := by
    change (U *ᵥ (U⁻¹ *ᵥ d)) j = d j
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec]
  simp_rw [hmix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← hsol j, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Complex.ofReal_mul]
  ring

/-- Equation (37) for every finite weighted family. -/
theorem spectral_extraction {ι : Type*} (S : Finset ι) (t w v : ι → ℂ)
    (hv : ∀ i ∈ S, v i ≠ 0)
    (hw : ∀ i ∈ S, 2 * w i - 1 = (v i + (v i)⁻¹) / 2)
    (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hU : IsUnit U.det)
    (A : Fin (n + 1) → ℂ)
    (hmix : ∀ k, A k = ∑ j, (U j k : ℂ) * ∑ i ∈ S, t i * w i ^ j.val) :
    ∑ k, ((U⁻¹ *ᵥ coeffColumn n) k : ℂ) * A k =
      ∑ i ∈ S, t i * ((v i) ^ n + ((v i)⁻¹) ^ n) / 2 := by
  rw [cancel_mixing U hU (coeffColumn n)
    (fun j => ∑ i ∈ S, t i * w i ^ j.val) A hmix]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i hi
  calc
    _ = t i * (∑ j : Fin (n + 1), (coeffColumn n j : ℂ) * w i ^ j.val) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [coeffColumn_eval, ← cheb_fold (w i) (v i) (hv i hi) (hw i hi) n]
      ring

/-- The absolute error budget for independent perturbations is attained. -/
theorem sharp_absolute_error {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ e : ι → ℝ, (∀ k, |e k| ≤ ε) →
      |∑ k, r k * e k| ≤ ε * ∑ k, |r k|) ∧
    ∃ e : ι → ℝ, (∀ k, |e k| ≤ ε) ∧
      (∑ k, r k * e k) = ε * ∑ k, |r k| := by
  constructor
  · intro e he
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro k _
    rw [abs_mul, mul_comm ε]
    exact mul_le_mul_of_nonneg_left (he k) (abs_nonneg _)
  · refine ⟨fun k => if 0 ≤ r k then ε else -ε, ?_, ?_⟩
    · intro k
      by_cases h : 0 ≤ r k <;> simp [h, abs_of_nonneg hε]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      by_cases h : 0 ≤ r k
      · rw [if_pos h, abs_of_nonneg h, mul_comm]
      · rw [if_neg h, abs_of_neg (lt_of_not_ge h)]
        ring

end RHRedPrimeRoot.RRProfile.BX22
end
