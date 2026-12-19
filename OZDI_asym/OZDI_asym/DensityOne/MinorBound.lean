import OZDI_asym.DensityOne.Tests
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.Ring

/-!
# A Cramer bound for the selected offset minor

Column j has its own integral denominator d j, at most D. For a time span T
and frequencies through K, one may take D = K^(2T). The bound uses H^g
even for the replacement determinant, losing one harmless factor H.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open scoped Matrix

def minorWeight (g : ℕ) (H : ℝ) (D : ℕ) : ℝ :=
  (g : ℝ) * (Nat.factorial g : ℝ) * H ^ g * (D : ℝ) ^ g

theorem minorWeight_mono {g J D : ℕ} {H : ℝ} (h : g ≤ J)
    (hH : 1 ≤ H) (hD : 0 < D) : minorWeight g H D ≤ minorWeight J H D := by
  have h0 : 0 ≤ H := zero_le_one.trans hH
  unfold minorWeight
  apply mul_le_mul _ (pow_le_pow_right₀ (Nat.one_le_cast.mpr hD) h) (by positivity)
    (by positivity)
  apply mul_le_mul _ (pow_le_pow_right₀ hH h) (by positivity) (by positivity)
  exact mul_le_mul (Nat.cast_le.mpr h) (Nat.cast_le.mpr (Nat.factorial_le h))
    (by positivity) (by positivity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum the absolute values of the Leibniz terms. -/
theorem abs_det_le_of_entries (A : Matrix ι ι ℝ) {H : ℝ}
    (ha : ∀ i j, |A i j| ≤ H) :
    |A.det| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * H ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, H ^ Fintype.card ι := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, ← Int.cast_abs, Int.isUnit_iff_abs_eq.mp (Equiv.Perm.sign σ).isUnit,
        Int.cast_one, one_mul, Finset.abs_prod]
      have h := Finset.prod_le_prod (s := Finset.univ)
        (fun i _ => abs_nonneg (A (σ i) i)) (fun i _ => ha (σ i) i)
      simpa only [Finset.prod_const, Finset.card_univ] using h
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- Clear denominators independently in each column. The resulting
integer determinant has absolute value at least one. -/
theorem det_lower_of_column_denominators (A : Matrix ι ι ℝ) {D : ℕ}
    (d : ι → ℕ) (hA : A.det ≠ 0) (hd : ∀ j, 0 < d j) (hD : ∀ j, d j ≤ D)
    (hz : ∀ i j, ∃ z : ℤ, (d j : ℝ) * A i j = (z : ℝ)) :
    1 ≤ (D : ℝ) ^ Fintype.card ι * |A.det| := by
  let B : Matrix ι ι ℤ := Matrix.of fun i j => Classical.choose (hz i j)
  have hmap : (Int.castRingHom ℝ).mapMatrix B =
      Matrix.of (fun i j => (d j : ℝ) * A i j) := by
    ext i j
    change ((Classical.choose (hz i j) : ℤ) : ℝ) = (d j : ℝ) * A i j
    exact (Classical.choose_spec (hz i j)).symm
  have hdet : (B.det : ℝ) = (∏ j, (d j : ℝ)) * A.det := by
    change (Int.castRingHom ℝ) B.det = _
    rw [RingHom.map_det, hmap]
    exact Matrix.det_mul_row (fun j => (d j : ℝ)) A
  have hp : 0 < ∏ j, (d j : ℝ) :=
    Finset.prod_pos fun j _ => Nat.cast_pos.mpr (hd j)
  have hn : B.det ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hdet
    exact (mul_ne_zero hp.ne' hA) hdet.symm
  have hz1 : (1 : ℤ) ≤ |B.det| := Int.one_le_iff_pos.mpr (abs_pos.mpr hn)
  have hr1 : (1 : ℝ) ≤ |(B.det : ℝ)| := by exact_mod_cast hz1
  rw [hdet, abs_mul, abs_of_pos hp] at hr1
  have hpD : (∏ j, (d j : ℝ)) ≤ (D : ℝ) ^ Fintype.card ι := by
    have h := Finset.prod_le_prod (s := Finset.univ)
      (fun j _ => Nat.cast_nonneg (α := ℝ) (d j))
      (fun j _ => Nat.cast_le.mpr (hD j))
    simpa only [Finset.prod_const, Finset.card_univ] using h
  exact hr1.trans (mul_le_mul_of_nonneg_right hpD (abs_nonneg _))

/-- Solve the row combination problem by applying Cramer's rule to the transpose. -/
theorem exists_bounded_weights (A : Matrix ι ι ℝ) (v : ι → ℝ) {H : ℝ} {D : ℕ}
    (d : ι → ℕ) (hA : A.det ≠ 0) (hH : 1 ≤ H)
    (ha : ∀ i j, |A i j| ≤ H) (hv : ∀ j, |v j| ≤ 1)
    (hd : ∀ j, 0 < d j) (hD : ∀ j, d j ≤ D)
    (hz : ∀ i j, ∃ z : ℤ, (d j : ℝ) * A i j = (z : ℝ)) :
    ∃ z : ι → ℝ, (∀ j, (∑ i, z i * A i j) = v j) ∧
      (∑ i, |z i|) ≤ minorWeight (Fintype.card ι) H D := by
  let y := Aᵀ.cramer v
  have hy (j : ι) : (∑ i, A i j * y i) = A.det * v j := by
    have h := congrFun (Matrix.mulVec_cramer Aᵀ v) j
    simpa only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, Matrix.det_transpose,
      Pi.smul_apply, smul_eq_mul, y] using h
  have hlow := det_lower_of_column_denominators A d hA hd hD hz
  have hy' (i : ι) : |y i| ≤
      (Nat.factorial (Fintype.card ι) : ℝ) * H ^ Fintype.card ι := by
    unfold y
    rw [Matrix.cramer_transpose_apply]
    apply abs_det_le_of_entries
    intro j k
    rw [Matrix.updateRow_apply]
    split
    · exact (hv k).trans hH
    · exact ha j k
  refine ⟨fun i => y i / A.det, ?_, ?_⟩
  · intro j
    calc
      _ = (∑ i, A i j * y i) / A.det := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [div_mul_eq_mul_div, mul_comm (y i)]
      _ = v j := by rw [hy, mul_comm A.det, mul_div_cancel_right₀ _ hA]
  · let C := (Nat.factorial (Fintype.card ι) : ℝ) * H ^ Fintype.card ι
    have h0 : 0 ≤ H := zero_le_one.trans hH
    have hc : 0 ≤ C := by unfold C; positivity
    calc
      _ ≤ ∑ _i : ι, C * (D : ℝ) ^ Fintype.card ι := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hA), mul_assoc]
        exact (hy' i).trans (le_mul_of_one_le_right hc hlow)
      _ = minorWeight (Fintype.card ι) H D := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        unfold C minorWeight
        ring

end Secondgen.Admission.OZDIAsym.DensityOne

end
