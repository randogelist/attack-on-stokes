import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE_uncompiled
import Mathlib.Data.ENNReal.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity

/-! WX06 supplication_02: Archimedean decay of the actual gridBound.
Prepared proof body; native verification pending. -/

noncomputable section
open scoped ENNReal
namespace NumberTheory.FrontdoorSpecialisation1

theorem wx06_grid_small (P : PrimeFamily) (T : ScalarTest P)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ gridBound P T m < ε := by
  by_cases htop : ε = ⊤
  · subst ε
    exact ⟨1, by decide, ENNReal.ofReal_lt_top⟩
  · let A : ℝ := (T.1 : ℝ) * (polyDegree T.2.2.2.1 : ℝ)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have he : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
    obtain ⟨m, hm⟩ := exists_nat_gt (A / ε.toReal)
    have hmR : 0 < (m : ℝ) := (div_nonneg hA he.le).trans_lt hm
    have hmN : 0 < m := by exact_mod_cast hmR
    have hmul : A < (m : ℝ) * ε.toReal := (div_lt_iff₀ he).1 hm
    have hdiv : A / (m : ℝ) < ε.toReal :=
      (div_lt_iff₀ hmR).2 (by simpa only [mul_comm] using hmul)
    refine ⟨m, hmN, ?_⟩
    change ENNReal.ofReal (A / (m : ℝ)) < ε
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff he).2 hdiv

end NumberTheory.FrontdoorSpecialisation1
