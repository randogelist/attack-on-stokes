import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Contract_uncompiled
import Frontdoor.VariableTailEdge
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Explicit proof obligations for the AX04 conditional subspine.
No global axioms. The parent digit convergence is supplied natively. -/

noncomputable section
open scoped BigOperators LSeries.notation
namespace NumberTheory.FrontdoorSpecialisation2

/-- AX04.01: exact sum of the cubic comparison sequence. -/
def AX04_CubicMajorant : Prop :=
  HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 3) dirichletLBound

/-- AX04.02: pointwise comparison of the actual shifted inner series. -/
def AX04_InnerComparison : Prop :=
  ∀ (i : DirichletLIndex) (r n : ℕ),
    ‖LSeries.term (↗(i.primitive.character))
      ((2 * i.weight + 1 + 2 * r : ℕ) : ℂ) n‖ ≤ 1 / (n : ℝ) ^ 3

/-- AX04.03: exact complex-to-real norm of the digit multiplier. -/
def AX04_DigitNorm : Prop :=
  ∀ (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (i : DirichletLIndex) (j : ℕ),
    ‖dirichletLTerm b σ c i j‖ =
      NumberTheory.Frontdoor.variableTerm b c.val j * ‖dirichletLValue i (j + 1)‖

end NumberTheory.FrontdoorSpecialisation2
