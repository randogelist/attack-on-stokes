import URHPivot.Spine.Words
import Mathlib

/-! Solvability over the rationals from strict positivity of a finite form. -/
set_option autoImplicit false
namespace URHConditional.Pivot

private def rowMapQ {n : ℕ} (a : MatQ n) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun x i := ∑ j, a i j * x j
  map_add' := by
    intro x y
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    funext i
    change (∑ j, a i j * (r * x j)) = r * ∑ j, a i j * x j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm (a i j) r (x j)

theorem solve_positive {n : ℕ} (a : MatQ n) (ha : Positive a) (b : Fin n → ℚ) :
    ∃ x : Fin n → ℚ, ∀ i, (∑ j, a i j * x j) = b i := by
  have trivialKernel (x : Fin n → ℚ) (hx : rowMapQ a x = 0) : x = 0 := by
    by_contra hne
    have vanishes : form a x = 0 := by
      unfold form
      refine Finset.sum_eq_zero fun i _ => ?_
      have hrow : (∑ j, a i j * x j) = 0 := congrFun hx i
      simp only [mul_assoc, ← Finset.mul_sum, hrow, mul_zero]
    exact (ha x hne).ne' vanishes
  have inj : Function.Injective (rowMapQ a) := by
    intro x y h
    apply sub_eq_zero.mp
    apply trivialKernel
    rw [map_sub, h, sub_self]
  have surj : Function.Surjective (rowMapQ a) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := rowMapQ a) rfl).mp inj
  obtain ⟨x, hx⟩ := surj b
  exact ⟨x, fun i => congrFun hx i⟩

end URHConditional.Pivot

#print axioms URHConditional.Pivot.solve_positive
