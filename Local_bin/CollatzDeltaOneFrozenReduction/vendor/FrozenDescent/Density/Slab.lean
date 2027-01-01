/- Adapted from Level.Descent.Density.Slab by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Signed
public import FrozenDescent.Density.Flux

/-! A whole block of adjacent precisions pays a single distance. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset
variable {k a m : ℕ} {F : ℕ → Prop}

theorem defect_nn (F : ℕ → Prop) (k a : ℕ) : 0 ≤ defect F k a :=
  sum_nonneg fun _ _ => div_nonneg (ticket_nonneg ..) (by positivity)

theorem defect_bound (F : ℕ → Prop) (ha : 0 < a) (hd : 3 ^ k ∣ a) :
    defect F k a ≤ 1 / (a : ℝ) := by
  have ha' : 0 < (a : ℝ) := by positivity
  calc
    _ ≤ ∑ y ∈ (Ico (2 * a) (6 * a)).filter Odd,
        rho k y / (2 * (a : ℝ)) / (6 * a) := by
      refine sum_le_sum fun y hy => ?_
      have hl : 2 * (a : ℝ) ≤ y := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hy).1).1
      refine le_trans (div_le_div_of_nonneg_left (ticket_nonneg ..) (by positivity :
        (0 : ℝ) < 6 * a) (by linarith)) ?_
      exact div_le_div_of_nonneg_right ((ticket_harm ..).trans
        (div_le_div_of_nonneg_left (rho_nn ..) (by positivity) hl)) (by positivity)
    _ ≤ ∑ y ∈ Ico (2 * a) (6 * a), rho k y / (2 * (a : ℝ)) / (6 * a) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
        div_nonneg (div_nonneg (rho_nn ..) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← sum_div, ← sum_div, rho_sum k (by omega) (dvd_mul_of_dvd_right hd _)
        (dvd_mul_of_dvd_right hd _)]
      push_cast
      field_simp
      <;> linarith

noncomputable def slab (F : ℕ → Prop) (a m : ℕ) : ℝ :=
  ∑ i ∈ range 5000, net F a (m + i)

theorem slab_balance (hf : Stable F) (ha : 2 ^ 640 ≤ a) (m : ℕ) :
    slab F (3 * a) (m + 1) - slab F a m =
    full F (m + 5000) (3 * a) (6 * a) - full F m (3 * a) (6 * a) +
    ∑ i ∈ range 5000, defect F (m + i) a := by
  let U := fun i => full F (m + i) (3 * a) (6 * a)
  have hsum := sum_range_sub U 5000
  rw [slab, slab, ← sum_sub_distrib]
  have he (i : ℕ) :
      net F (3 * a) (m + 1 + i) - net F a (m + i) =
      U (i + 1) - U i + defect F (m + i) a := by
    rw [show m + 1 + i = m + i + 1 by omega, balance hf ha]
    simp only [U, Nat.add_assoc]
  simp_rw [he]
  rw [sum_add_distrib, hsum]
  rfl

theorem slab_move (hf : Stable F) (ha : 2 ^ 640 ≤ a) (hd : 3 ^ (m + 4999) ∣ a) :
    |slab F (3 * a) (m + 1) - slab F a m| ≤
      dist (Nat.le_add_right m 5000) / 2 + 5000 / (a : ℝ) := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have he : 0 < 3 * a := by omega
  have hv : 3 ^ (m + 5000) ∣ 3 * a := by
    rw [show m + 5000 = m + 4999 + 1 by omega, pow_succ']
    exact Nat.mul_dvd_mul_left _ hd
  have hi := signed_upper F (Nat.le_add_right m 5000) he hv
  have hj := signed_lower F (Nat.le_add_right m 5000) he hv
  rw [slab_balance hf ha, show 6 * a = 2 * (3 * a) by omega]
  refine (abs_add_le ..).trans (add_le_add (abs_sub_le_iff.mpr ⟨hi,hj⟩) ?_)
  rw [abs_of_nonneg (sum_nonneg fun i _ => defect_nn F (m + i) a)]
  refine (sum_le_sum (s := range 5000) (g := fun _ => 1 / (a : ℝ)) ?_).trans_eq ?_
  · intro i hi'
    have := mem_range.mp hi'
    exact defect_bound F hp ((pow_dvd_pow 3 (by omega : m + i ≤ m + 4999)).trans hd)
  · rw [sum_const, nsmul_eq_mul, card_range]
    push_cast
    ring

end CollatzLocal.Descent
end
