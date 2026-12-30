import CollatzDeltaOne.GoodPaths.Core

/-! A single contribution bound for all three inverse weight estimates. -/
namespace CollatzDeltaOne.GoodPaths
open Finset
noncomputable section
set_option autoImplicit false

theorem weight_from_node {s y : ℕ} (hy : y ∈ Inverse.layer s) (t : ℕ) :
    Inverse.factor s y * W t y ≤ Inverse.weight (s+t) := by
  have hn (n : ℕ) (_ : n ∈ fiber s 4) : 0 ≤ Inverse.factor s n * W t n :=
    mul_nonneg (Inverse.factor_nonneg s n)
      (op_nonneg t (f := fun _ => 1) (fun _ _ => zero_le_one) n)
  have he : W (s+t) 4 = op s (W t) 4 :=
    congrFun (op_add s t (fun _ => 1)) 4
  rw [← W_at_four, he]
  exact single_le_sum (f := fun n => Inverse.factor s n * W t n)
    hn (show y ∈ fiber s 4 from hy)

theorem weight_from_bounds {s t y : ℕ} {a b : ℝ} (hy : y ∈ Inverse.layer s)
    (ha : a ≤ Inverse.factor s y) (hb : b ≤ W t y) (hb0 : 0 ≤ b) :
    a * b ≤ Inverse.weight (s+t) :=
  (mul_le_mul ha hb hb0 (Inverse.factor_nonneg s y)).trans (weight_from_node hy t)

end
end CollatzDeltaOne.GoodPaths
