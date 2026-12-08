import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_01.CubicMajorant_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_02.InnerComparison_uncompiled
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Initial AX04 construction: compare the actual shifted L-series,
including its zero term, with the exact cubic majorant. -/

noncomputable section

open scoped BigOperators LSeries.notation

namespace NumberTheory.FrontdoorSpecialisation2

/-- Compatibility readout of the independently supplied pointwise comparison. -/
theorem ax04_inner_term_le (i : DirichletLIndex) (r n : ℕ) :
    ‖LSeries.term (↗(i.primitive.character))
      ((2 * i.weight + 1 + 2 * r : ℕ) : ℂ) n‖ ≤ ax04CubicMajorant n :=
  ax04_innerComparison_provided i r n

theorem ax04_inner_norm_summable (i : DirichletLIndex) (r : ℕ) :
    Summable (fun n : ℕ => ‖LSeries.term (↗(i.primitive.character))
      ((2 * i.weight + 1 + 2 * r : ℕ) : ℂ) n‖) := by
  refine ax04_cubicMajorant_summable.of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact ax04_inner_term_le i r n

theorem ax04_inner_summable (i : DirichletLIndex) (r : ℕ) :
    Summable (LSeries.term (↗(i.primitive.character))
      ((2 * i.weight + 1 + 2 * r : ℕ) : ℂ)) :=
  (ax04_inner_norm_summable i r).of_norm

theorem ax04_uniform_bound (i : DirichletLIndex) (r : ℕ) :
    ‖dirichletLValue i r‖ ≤ dirichletLBound := by
  change ‖∑' n : ℕ, LSeries.term (↗(i.primitive.character))
      ((2 * i.weight + 1 + 2 * r : ℕ) : ℂ) n‖ ≤ dirichletLBound
  exact tsum_of_norm_bounded ax04_cubicMajorant_hasSum
    (ax04_inner_term_le i r)

end NumberTheory.FrontdoorSpecialisation2
