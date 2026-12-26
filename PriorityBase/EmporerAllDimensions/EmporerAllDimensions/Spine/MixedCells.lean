import EmporerAllDimensions.Spine.BX01
import EmporerAllDimensions.Spine.BX02
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The weight of a mixed frequency is the Euclidean norm of (1, 2πξ).
Only the last b coordinates move inside a cell. In particular the loss
is independent of the number of periodic coordinates and is one for b = 0.
-/

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.MixedCells

open scoped BigOperators

variable {b d : ℕ}

def shift (a : ℕ) (θ : Residual b) : Residual (a + b) :=
  Fin.append (fun _ : Fin a => (0 : ℝ)) θ

def frequency (a : ℕ) (k : Lattice (a + b)) (θ : Residual b) : Residual (a + b) :=
  BX01.assemble k (shift a θ)

def cellWeightSq (a : ℕ) (k : Lattice (a + b)) (θ : Residual b) : ℝ :=
  1 + 4 * Real.pi ^ 2 * ∑ j, frequency a k θ j ^ 2

def cellWeight (a : ℕ) (k : Lattice (a + b)) (θ : Residual b) : ℝ :=
  Real.sqrt (cellWeightSq a k θ)

def cellConstant (b : ℕ) : ℝ := 1 + Real.pi * Real.sqrt b

theorem constant_pos (b : ℕ) : 0 < cellConstant b := by
  unfold cellConstant
  positivity

@[simp] theorem constant_zero : cellConstant 0 = 1 := by simp [cellConstant]

theorem frequency_left (a : ℕ) (k : Lattice (a + b)) (θ : Residual b) (i : Fin a) :
    frequency a k θ (Fin.castAdd b i) = (k (Fin.castAdd b i) : ℝ) := by
  simp only [frequency, BX01.assemble, shift, Fin.append_left, add_zero]

theorem frequency_right (a : ℕ) (k : Lattice (a + b)) (θ : Residual b) (i : Fin b) :
    frequency a k θ (Fin.natAdd a i) = (k (Fin.natAdd a i) : ℝ) + θ i := by
  simp only [frequency, BX01.assemble, shift, Fin.append_right]

theorem cellWeight_sq (a : ℕ) (k : Lattice (a + b)) (θ : Residual b) :
    cellWeight a k θ ^ 2 = cellWeightSq a k θ :=
  Real.sq_sqrt (by unfold cellWeightSq; positivity)

theorem one_le_cellWeight (a : ℕ) (k : Lattice (a + b)) (θ : Residual b) :
    1 ≤ cellWeight a k θ := by
  have hn : 0 ≤ cellWeight a k θ := Real.sqrt_nonneg _
  apply (sq_le_sq₀ zero_le_one hn).mp
  rw [one_pow, cellWeight_sq]
  unfold cellWeightSq
  exact le_add_of_nonneg_right (by positivity)

private def lift (x : Residual d) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ : Fin (d + 1) => ℝ) 1
    (fun j : Fin d => 2 * Real.pi * x j))

private theorem lift_sq (x : Residual d) :
    ‖lift x‖ ^ 2 = 1 + 4 * Real.pi ^ 2 * ∑ j, x j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [lift, PiLp.toLp_apply, Fin.cons_zero, Fin.cons_succ, one_pow, mul_pow]
  rw [← Finset.mul_sum]
  ring

private theorem lift_sub_sq (x y : Residual d) :
    ‖lift x - lift y‖ ^ 2 = 4 * Real.pi ^ 2 * ∑ j, (x j - y j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [PiLp.sub_apply, lift, PiLp.toLp_apply, Fin.cons_zero, Fin.cons_succ,
    sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, ← mul_sub, mul_pow]
  rw [← Finset.mul_sum]
  ring

theorem shift_sq (a : ℕ) (θ : Residual b) :
    (∑ j, shift a θ j ^ 2) = ∑ j, θ j ^ 2 := by
  rw [Fin.sum_univ_add]
  simp [shift]

/-- The first inequality preceding (4) holds for every residual vector. -/
theorem weight_variation (a : ℕ) (k : Lattice (a + b)) (θ : Residual b) :
    |cellWeight a k θ - BX02.radial k| ≤
      2 * Real.pi * Real.sqrt (∑ j, θ j ^ 2) := by
  let z : Residual (a + b) := fun j => (k j : ℝ)
  have hk : BX02.radial k = ‖lift z‖ :=
    (congrArg Real.sqrt (lift_sq z)).symm.trans (Real.sqrt_sq (norm_nonneg _))
  have hθ : cellWeight a k θ = ‖lift (frequency a k θ)‖ :=
    (congrArg Real.sqrt (lift_sq (frequency a k θ))).symm.trans (Real.sqrt_sq (norm_nonneg _))
  rw [hθ, hk]
  apply (abs_norm_sub_norm_le (lift (frequency a k θ)) (lift z)).trans
  have hp : 0 ≤ 2 * Real.pi * Real.sqrt (∑ j, θ j ^ 2) := by positivity
  apply (sq_le_sq₀ (norm_nonneg (lift (frequency a k θ) - lift z)) hp).mp
  rw [lift_sub_sq]
  simp only [frequency, BX01.assemble, z, add_sub_cancel_left]
  rw [shift_sq, mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (θ j)))]
  exact le_of_eq (by ring)

theorem cube_radius (θ : Residual b) (hθ : θ ∈ cube b) :
    2 * Real.sqrt (∑ j, θ j ^ 2) ≤ Real.sqrt b := by
  have h (j : Fin b) : θ j ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hj : |θ j| ≤ 1 / 2 := abs_le.mpr ⟨(hθ j).1, (hθ j).2.le⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj 2
  have hs : ∑ j, θ j ^ 2 ≤ (b : ℝ) * (1 / 2 : ℝ) ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  have hn : 0 ≤ 2 * Real.sqrt (∑ j, θ j ^ 2) := by positivity
  apply (sq_le_sq₀ hn (Real.sqrt_nonneg (b : ℝ))).mp
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (θ j))),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) b)]
  linarith

theorem cell_variation (a : ℕ) (k : Lattice (a + b)) (θ : Residual b) (hθ : θ ∈ cube b) :
    |cellWeight a k θ - BX02.radial k| ≤ Real.pi * Real.sqrt b := by
  apply (weight_variation a k θ).trans
  rw [mul_comm (2 : ℝ) Real.pi, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cube_radius θ hθ) Real.pi_pos.le

/-- Formula (4), with no lower bound on either dimension. -/
theorem compare_weights (a : ℕ) (k : Lattice (a + b)) (θ : Residual b) (hθ : θ ∈ cube b) :
    (cellConstant b)⁻¹ * BX02.radial k ≤ cellWeight a k θ ∧
      cellWeight a k θ ≤ cellConstant b * BX02.radial k := by
  obtain ⟨hl, hu⟩ := abs_le.mp (cell_variation a k θ hθ)
  have hp : 0 ≤ Real.pi * Real.sqrt b := by positivity
  constructor
  · rw [inv_mul_le_iff₀ (constant_pos b)]
    unfold cellConstant
    linarith only [hl, le_mul_of_one_le_right hp (one_le_cellWeight a k θ)]
  · unfold cellConstant
    linarith only [hu, le_mul_of_one_le_right hp (BX02.weight_lower k).1]

/-- The natural-order version uses the same squared lattice weight as levelTerm. -/
theorem compare_powers (a : ℕ) (k : Lattice (a + b)) (θ : Residual b) (hθ : θ ∈ cube b)
    (m : ℕ) :
    (cellConstant b ^ (2 * m))⁻¹ * weightSq k ^ m ≤ cellWeightSq a k θ ^ m ∧
      cellWeightSq a k θ ^ m ≤ cellConstant b ^ (2 * m) * weightSq k ^ m := by
  obtain ⟨hl, hu⟩ := compare_weights a k θ hθ
  have hk : BX02.radial k ^ (2 * m) = weightSq k ^ m := by
    have hs : BX02.radial k ^ 2 = weightSq k := Real.sq_sqrt (by unfold weightSq; positivity)
    rw [pow_mul, hs]
  have ht : cellWeight a k θ ^ (2 * m) = cellWeightSq a k θ ^ m := by
    rw [pow_mul, cellWeight_sq]
  have hn : 0 ≤ (cellConstant b)⁻¹ * BX02.radial k :=
    mul_nonneg (inv_nonneg.mpr (constant_pos b).le) (zero_le_one.trans (BX02.weight_lower k).1)
  have h₁ := pow_le_pow_left₀ hn hl (2 * m)
  have h₂ := pow_le_pow_left₀ (zero_le_one.trans (one_le_cellWeight a k θ)) hu (2 * m)
  rw [mul_pow, inv_pow, hk, ht] at h₁
  rw [mul_pow, hk, ht] at h₂
  exact ⟨h₁, h₂⟩

end EmporerAllDimensions.MixedCells
end
