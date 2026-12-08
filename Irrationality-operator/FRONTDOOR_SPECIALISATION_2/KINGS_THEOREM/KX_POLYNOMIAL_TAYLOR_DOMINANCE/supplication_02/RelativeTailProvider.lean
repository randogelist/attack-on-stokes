import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_02.SignedDifferenceProvider
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_04.MaximalSeries_uncompiled
import Frontdoor.VariableTailEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! Scoped KX03 relative dominance. Prepared proof source; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor
open scoped BigOperators

/-- The full-family tail bound has a sufficiently small constant already
at every digit: w_(j+1) >= (j+4)^2 >= 16 >= 12.
No interior-parameter exponential weight is required. -/
theorem kx03_full_tail_le_sixth_inv (b : ℕ) (hb : 2 ≤ b) (j : ℕ) :
    variableTail b (alphabet b 1) (j+1) ≤
      1 / (6 * (denom b (j+1) : ℝ)) := by
  let q : ℝ := (denom b (j+1) : ℝ)
  let w : ℝ := (weight b 1 (j+1) : ℝ)
  have hq : 0 < q := denom_cast_positive b (j+1)
  have hfour : 4 ≤ (j+1)+3 := by omega
  have h16 : 16 ≤ ((j+1)+3)^2 := by
    simpa only [pow_two] using (Nat.mul_le_mul hfour hfour)
  have hwN : 12 ≤ weight b 1 (j+1) :=
    (show (12 : ℕ) ≤ 16 by decide).trans
      (h16.trans (cutoff_le_weight b 1 (j+1) (cubic_cutoff b hb (j+1))))
  have hw12 : (12 : ℝ) ≤ w := by
    dsimp [w]
    exact_mod_cast hwN
  have hw : 0 < w := by linarith
  have ht := (variableTail_bounds b hb 1 (by norm_num) le_rfl
    (alphabet b 1) (ax05_maximal_code_admissible b hb 1) (j+1)).2
  change variableTail b (alphabet b 1) (j+1) ≤ 2 / (w*q) at ht
  change variableTail b (alphabet b 1) (j+1) ≤ 1 / (6*q)
  apply ht.trans
  apply (div_le_div_iff₀ (mul_pos hw hq) (by positivity : 0 < 6*q)).2
  have hcross := mul_le_mul_of_nonneg_right hw12 hq.le
  nlinarith only [hcross]

/-- An upper bound C for all later shifted coefficients is enough to
bound the actual AX06 tail by C/(6q). This also works for N=1. -/
theorem kx03_tail_le_of_shift_upper {b : ℕ} (hb : 2 ≤ b)
    (g : DirichletLIndex →₀ ℂ) (c d : FullCode b) (j : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hShift : ∀ n : ℕ, j+1 ≤ n → ‖relationShift g (n+1)‖ ≤ C) :
    ‖ax06SubspineTail g c d j‖ ≤
      C * (1 / (6 * (denom b (j+1) : ℝ))) := by
  have hm : Summable (fun k : ℕ => variableTerm b (alphabet b 1) (k+(j+1))) :=
    (summable_nat_add_iff (j+1)).2 (ax05_maximal_series_summable b hb 1)
  have hterm : ∀ k : ℕ, ‖ax06SubspineTerm g c d (k+(j+1))‖ ≤
      C * variableTerm b (alphabet b 1) (k+(j+1)) := by
    intro k
    rw [kx03_first_norm_eq]
    calc
      _ ≤ variableTerm b (alphabet b 1) (k+(j+1)) * C :=
        mul_le_mul (kx03_digitScale_le_maximal c d _) (hShift _ (by omega))
          (norm_nonneg _) (variableTerm_nonneg b (alphabet b 1) _)
      _ = _ := mul_comm _ _
  calc
    ‖ax06SubspineTail g c d j‖ ≤
        ∑' k : ℕ, C * variableTerm b (alphabet b 1) (k+(j+1)) :=
      tsum_of_norm_bounded (hm.mul_left C).hasSum hterm
    _ = C * variableTail b (alphabet b 1) (j+1) := hm.tsum_mul_left C
    _ ≤ _ := mul_le_mul_of_nonneg_left (kx03_full_tail_le_sixth_inv b hb j) hC

end NumberTheory.FrontdoorSpecialisation2.Kings
