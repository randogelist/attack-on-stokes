import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_01.CubicMajorant_uncompiled
import Frontdoor.VariableTailEdge
import Mathlib.Analysis.Complex.Norm

/-! Initial AX04 construction: the outer unweighted digit series is
provided by the existing FRONTDOOR endpoint, not a new AX assumption. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax04_digitSeries_summable (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (c : FrontdoorCode b σ) :
    Summable (NumberTheory.Frontdoor.variableTerm b c.val) :=
  NumberTheory.Frontdoor.variable_series_summable b hb σ c.val c.property

theorem ax04_term_norm_eq (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (i : DirichletLIndex) (j : ℕ) :
    ‖dirichletLTerm b σ c i j‖ =
      NumberTheory.Frontdoor.variableTerm b c.val j * ‖dirichletLValue i (j + 1)‖ := by
  simp only [dirichletLTerm, norm_mul, norm_div, Complex.norm_natCast,
    NumberTheory.Frontdoor.variableTerm]

end NumberTheory.FrontdoorSpecialisation2
