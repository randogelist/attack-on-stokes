import URHPivot.Spine.Words
import Mathlib

/-! Splitting a rational quadratic form along a vanishing cross term. -/
set_option autoImplicit false

namespace URHConditional.Pivot

theorem form_orthogonal {m : ℕ} (a : MatQ m) (hs : SymmQ a)
    (v w : Fin m → ℚ) (h : ∀ i, (∑ j, a i j * v j) * w i = 0) :
    form a (v + w) = form a v + form a w := by
  have hwv : (∑ i, ∑ j, w i * a i j * v j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    calc
      _ = (∑ j, a i j * v j) * w i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = 0 := h i
  have hvw : (∑ i, ∑ j, v i * a i j * w j) = 0 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ i, ∑ j, w i * a i j * v j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hs j i]
        ring
      _ = 0 := hwv
  simp only [form, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib,
    hwv, hvw, add_zero, zero_add]

theorem dot_sub {m : ℕ} (a : MatQ m) (v w : Fin m → ℚ) (i : Fin m) :
    (∑ j, a i j * (v - w) j) = (∑ j, a i j * v j) - ∑ j, a i j * w j := by
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

#print axioms form_orthogonal
#print axioms dot_sub

end URHConditional.Pivot
