import Mathlib.Analysis.PSeries
import Mathlib.Tactic.NormNum

/-!
The actual zeta-seven Dirichlet series, with no analytic-continuation import.
The separate standard-identification module proves its agreement with riemannZeta.
Prepared source only.
-/
set_option autoImplicit false
noncomputable section

namespace Zeta7Spine.SeriesIsolation.Value

def term (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ (7 : ℕ)

def value : ℝ := ∑' n : ℕ, term n

theorem summable_term : Summable term := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (7 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hinj : Function.Injective (fun n : ℕ => n + 1) := by
    intro a b hab
    exact Nat.succ.inj hab
  have hs := h.comp_injective (i := fun n : ℕ => n + 1) hinj
  change Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (7 : ℕ)) at hs
  simpa only [term, Nat.cast_add, Nat.cast_one] using hs

end Zeta7Spine.SeriesIsolation.Value
