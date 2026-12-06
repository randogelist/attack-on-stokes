import Zeta3Anchor.Elementary
import Mathlib.Tactic

/-!
Mathlib-only analytic bridge.  No upstream Apéry/Beukers proof is needed for
this module.  Both sides denote the *actual* Riemann zeta value at three.
-/

noncomputable section
namespace Zeta3Anchor

/-- Standard Riemann-zeta value equals the canonical real rational series. -/
theorem ZETA3_RIEMANN_IDENTIFIED :
    riemannZeta 3 = (zetaThree : ℂ) := by
  unfold zetaThree
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp)]
  simp_rw [← Complex.ofReal_natCast]
  norm_cast
  all_goals simp [Nat.cast_pow, Nat.cast_add, Nat.cast_one]

end Zeta3Anchor
