-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Landing

/-! A binary exceptional set of small counting measure also has small trit weight. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent

open CollatzPosDens

variable {n a : ℕ} {S : Finset ℕ}

private theorem clip_rare {g r : ℝ} (hp : (0 : ℝ) < n) :
    r ≤ |r - g| + g ^ 2 / (n : ℝ) ^ 4 + (n : ℝ) ^ 4 := by
  have h : g ≤ g ^ 2 / (n : ℝ) ^ 4 + (n : ℝ) ^ 4 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (g - (n : ℝ) ^ 4), sq_nonneg g, sq_nonneg ((n : ℝ) ^ 4)]
  linarith only [h, le_abs_self (r - g)]

theorem rare_weight (hn : 1 ≤ n) (hd : 3 ^ n ∣ a) (h : S ⊆ Ico a (18 * a))
    (hc : (S.card : ℝ) * (n : ℝ) ^ 8 ≤ 144 * a) :
    ∑ x ∈ S, rho n x ≤ (a : ℝ) * (2000 / (n : ℝ) ^ 2) := by
  obtain ⟨g, h1, h2⟩ := approximation hn
  let f := fun y => |refDensity n y - g y|
  let u := fun y => g y ^ 2
  have period (v : ResidueGroup n → ℝ) :
      ∑ x ∈ Ico a (18 * a), v x = 17 * a * residueAvg n v := by
    rw [period_span n v (by omega) hd (dvd_mul_of_dvd_right hd 18)]
    push_cast
    ring
  have l : (S.card : ℝ) * (n : ℝ) ^ 4 ≤ 144 * a / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_assoc, ←pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      (by decide : 4 + 2 ≤ 8)) (Nat.cast_nonneg S.card)).trans hc
  calc
    _ ≤ ∑ x ∈ S, (f x + u x / (n : ℝ) ^ 4 + (n : ℝ) ^ 4) :=
      sum_le_sum fun x _ => clip_rare (g := g x) (by positivity)
    _ ≤ (∑ x ∈ Ico a (18 * a), (f x + u x / (n : ℝ) ^ 4)) + 144 * a / (n : ℝ) ^ 2 := by
      conv_lhs => rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      refine add_le_add (sum_le_sum_of_subset_of_nonneg h fun x _ _ => ?_) l
      unfold f u
      positivity
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_div, period f, period u]
      refine le_trans (add_le_add_left (add_le_add
        (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 17 * a))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2
          (by positivity : (0 : ℝ) ≤ 17 * a)) (by positivity : (0 : ℝ) ≤ n ^ 4))) _) ?_
      field_simp
      linarith only [Nat.cast_nonneg (α := ℝ) a]

end CollatzLocal.Power
end
