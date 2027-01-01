-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Band

/-! Summation of the trit truncation error over geometric bands. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent

open CollatzPosDens CollatzPosDens.Level.FixedTime CollatzLocal.Five

variable {m n r : ℕ}

theorem dist_split (h : m ≤ r) (g : r ≤ n) :
    dist (h.trans g) ≤ dist h + dist g := by
  rw [dist_proj _ (le_refl n), dist_proj h g, dist_proj g (le_refl n), add_comm]
  exact avgDist_tri _ _ _

private theorem band_total (h : 92000 ≤ m) (le : m ≤ n) :
    dist le + 1400000 / (n : ℝ) ^ 2 ≤ 1500000 / (m : ℝ) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hn : (0 : ℝ) < n := hm.trans_le (Nat.cast_le.mpr le)
    by_cases hw : 20 * (n - m) ≤ n
    · refine (add_le_add_left (relative_bound (h.trans le) le hw) _).trans ?_
      rw [← add_div]
      exact div_le_div₀ (by norm_num) (by norm_num) (by positivity)
        (pow_le_pow_left₀ hm.le (Nat.cast_le.mpr le) _)
    let r := n - n / 20
    have mr : m ≤ r := by unfold r; omega
    have rn : r < n := by unfold r; omega
    have hr : (0 : ℝ) < r := hm.trans_le (Nat.cast_le.mpr mr)
    have hw' : 20 * (n - r) ≤ n := by unfold r; omega
    have gain : 94000 / (n : ℝ) ^ 2 + 1400000 / (n : ℝ) ^ 2 ≤ 1400000 / (r : ℝ) ^ 2 := by
      have hx : 100 * (r : ℝ) ≤ 96 * (n : ℝ) := by
        exact_mod_cast (show 100 * r ≤ 96 * n by unfold r; omega)
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [pow_le_pow_left₀ (by positivity) hx 2, sq_nonneg (n : ℝ)]
    refine le_trans ?_ (ih r rn mr)
    refine (add_le_add_left (dist_split mr rn.le) _).trans ?_
    rw [add_assoc]
    exact add_le_add_right
      ((add_le_add_left (relative_bound (h.trans le) rn.le hw') _).trans gain) _

theorem full_band (h : 92000 ≤ m) (le : m ≤ n) :
    dist le ≤ 1500000 / (m : ℝ) ^ 2 :=
  (le_add_of_nonneg_right (by positivity)).trans (band_total h le)

end CollatzLocal.Power
end
