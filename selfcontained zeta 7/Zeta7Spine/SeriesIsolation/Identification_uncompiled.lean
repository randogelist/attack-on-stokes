import Zeta7Spine.SeriesIsolation.Value_uncompiled
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Lean.Elab.Tactic.NormCast
import Mathlib.Tactic.NormNum

/-!
Standard value bridge, separate from the series-only receiver.
Adapted from the project's zeta-three riemannZeta_three_eq proof.
Prepared source; no Lean check.
-/
set_option autoImplicit false
noncomputable section

namespace Zeta7Spine.SeriesIsolation.Identification

theorem riemannZeta_seven_eq :
    riemannZeta (7 : ℂ) = (Zeta7Spine.SeriesIsolation.Value.value : ℂ) := by
  unfold Zeta7Spine.SeriesIsolation.Value.value Zeta7Spine.SeriesIsolation.Value.term
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp)]
  simp_rw [← Complex.ofReal_natCast]
  norm_cast
  all_goals simp [Nat.cast_pow, Nat.cast_add, Nat.cast_one]

theorem riemannZeta_seven_re_eq :
    (riemannZeta (7 : ℂ)).re = Zeta7Spine.SeriesIsolation.Value.value := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re riemannZeta_seven_eq

end Zeta7Spine.SeriesIsolation.Identification
