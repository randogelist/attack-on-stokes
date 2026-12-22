import URHFive.Spine.Gram
import URHConditional.Spine.Grid

/-! E04 specialization. Keep the original m⁻² diagonal exactly. -/
set_option autoImplicit false
namespace URHFive
open URHConditional Matrix

def samples (c : Code) (m : ℕ) (i : Fin m) : ℚ := sample c m i.val

def frozen (c : Code) (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  fun i j => grid c m i.val j.val

theorem frozen_decomposition (c : Code) (m : ℕ) :
    frozen c m =
      diagonal (samples c m) * K 11 m + K 11 m * diagonal (samples c m) +
        ((m : ℚ)⁻¹)^2 • (1 : Matrix (Fin m) (Fin m) ℚ) := by
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp only [frozen, grid, samples, K, Nat.cast_ofNat, if_pos rfl]
    ring
  · have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp only [frozen, grid, samples, K, Nat.cast_ofNat, if_neg h, if_neg hn]
    ring

theorem frozen_jacobi (c : Code) (m : ℕ) :
    R 11 m * frozen c m * (R 11 m)ᵀ -
        ((m : ℚ)⁻¹)^2 • (R 11 m * (R 11 m)ᵀ) = gp 11 m (samples c m) := by
  rw [gp, frozen_decomposition, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, add_sub_cancel_right]

theorem frozen_signed_differences (c : Code) (m : ℕ) (l r : Fin m) (hr : r < l) :
    (R 11 m * frozen c m * (R 11 m)ᵀ -
      ((m : ℚ)⁻¹)^2 • (R 11 m * (R 11 m)ᵀ)) l r =
        ∑ i ∈ Finset.Ioc r l, R 11 m l i * (sample c m i.val - sample c m r.val) *
          frac 11 r.val (11 + (i.val : ℚ)) := by
  rw [frozen_jacobi]
  simpa only [samples, Nat.cast_ofNat] using
    gp_jacobi_entry 11 m (by decide) (samples c m) l r hr

end URHFive

#print axioms URHFive.frozen_signed_differences
