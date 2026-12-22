import CX_CUT_Integer
import UniversalRows

/-!
Localized reductions for the filtered monic and cubic inequalities.
These lemmas convert the three analytic estimates to the required strict
inequalities. They do not assume any global moment or divisor test.
-/
set_option autoImplicit false
noncomputable section

namespace CutConstruction
open CubicMoment IntegerBounds

theorem polyCost_lower (xs : List ℤ) :
    12 * (xs.length : ℝ) ≤ (polyCost xs : ℝ) := by
  let d := max 1 xs.length
  have hd : xs.length ≤ d := le_max_right _ _
  have hb : 3 ≤ d * (d - 1) * height xs + 3 := by omega
  have h : 12 * xs.length ≤ polyCost xs := by
    change 12 * xs.length ≤ 4 * (d * (d * (d - 1) * height xs + 3))
    rw [show 12 * xs.length = 4 * (xs.length * 3) by ring]
    exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hd hb)
  exact_mod_cast h

private theorem scale_budget (c B k : ℕ)
    (h : c * 7^k < 10 * 1024 * B * k^3 * 6^k) :
    (c : ℝ) / 10 * (7 / 6 : ℝ)^k < 1024 * (B : ℝ) * (k : ℝ)^3 := by
  have h' : (c : ℝ) * 7^k < 10 * 1024 * (B : ℝ) * (k : ℝ)^3 * 6^k := by
    exact_mod_cast h
  rw [div_pow, div_mul_div_comm]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith only [h']

private theorem filtered_of_budget (xs : List ℤ) (hx : xs ≠ [])
    (k c B : ℕ) (A : ℝ) (hA : A = (c : ℝ) / 10)
    (hcost : 4 * (B : ℝ) * (xs.length : ℝ) ≤ (polyCost xs : ℝ))
    (hbudget : c * 7^k < 10 * 1024 * B * k^3 * 6^k)
    (est : |moment (oneCut (filtered xs)) k| ≤
      A * (xs.length : ℝ) * (7 / 6 : ℝ)^k) :
    |moment (oneCut (filtered xs)) k| <
      256 * (polyCost xs : ℝ) * (k : ℝ)^3 := by
  have hp : 0 < xs.length := by
    cases xs with
    | nil => exact False.elim (hx rfl)
    | cons x xs => exact Nat.succ_pos _
  have hp' : 0 < (xs.length : ℝ) := Nat.cast_pos.mpr hp
  have hc : 1024 * (B : ℝ) * (xs.length : ℝ) ≤ 256 * (polyCost xs : ℝ) := by
    linarith only [hcost]
  calc
    _ ≤ A * (xs.length : ℝ) * (7 / 6 : ℝ)^k := est
    _ = ((c : ℝ) / 10 * (7 / 6 : ℝ)^k) * (xs.length : ℝ) := by rw [hA]; ring
    _ < (1024 * (B : ℝ) * (k : ℝ)^3) * (xs.length : ℝ) :=
      mul_lt_mul_of_pos_right (scale_budget c B k hbudget) hp'
    _ = (1024 * (B : ℝ) * (xs.length : ℝ)) * (k : ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

theorem monic_small_of_estimate (xs : List ℤ) (hx : xs ≠ [])
    (k : ℕ) (hk : 1 ≤ k) (hu : k < 100)
    (est : |moment (oneCut (filtered xs)) k| ≤
      386 * (xs.length : ℝ) * (7 / 6 : ℝ)^k) :
    |moment (oneCut (filtered xs)) k| <
      256 * (polyCost xs : ℝ) * (k : ℝ)^3 := by
  refine filtered_of_budget xs hx k 3860 3 386 (by norm_num) ?_ ?_ est
  · rw [show 4 * ((3 : ℕ) : ℝ) = 12 by norm_num]
    exact polyCost_lower xs
  · simpa only [rowLHS, if_pos hu] using monic_budget k hk (by omega)

theorem monic_medium_of_estimate (xs : List ℤ) (hx : xs ≠ [])
    (k : ℕ) (hl : 100 ≤ k) (hu : k ≤ 130)
    (est : |moment (oneCut (filtered xs)) k| ≤
      (133 / 10 : ℝ) * (xs.length : ℝ) * (7 / 6 : ℝ)^k) :
    |moment (oneCut (filtered xs)) k| <
      256 * (polyCost xs : ℝ) * (k : ℝ)^3 := by
  refine filtered_of_budget xs hx k 133 3 (133 / 10) (by norm_num) ?_ ?_ est
  · rw [show 4 * ((3 : ℕ) : ℝ) = 12 by norm_num]
    exact polyCost_lower xs
  · simpa only [rowLHS, if_neg (not_lt.mpr hl), if_pos hu] using
      monic_budget k (by omega) hu

theorem cubic_large_of_estimate (k : ℕ) (hl : 130 < k) (hu : k ≤ 144)
    (est : |moment (oneCut (filtered [-2, 0, 0])) k| ≤
      14 * 3 * (7 / 6 : ℝ)^k) :
    |moment (oneCut (filtered [-2, 0, 0])) k| <
      256 * 252 * (k : ℝ)^3 := by
  have hc : polyCost [-2, 0, 0] = 252 := by decide
  have hc' : (polyCost [-2, 0, 0] : ℝ) = 252 := by exact_mod_cast hc
  rw [← hc']
  refine filtered_of_budget [-2, 0, 0] (by simp) k 140 21 14 (by norm_num) ?_ ?_ ?_
  · rw [hc']
    norm_num
  · have hn : ¬ k < 100 := by omega
    simpa only [rowLHS, if_neg hn, if_neg (not_le.mpr hl)] using
      cubic_budget k (by omega) hu
  · rw [show (([-2, 0, 0] : List ℤ).length : ℝ) = 3 by norm_num]
    exact est

end CutConstruction
end
