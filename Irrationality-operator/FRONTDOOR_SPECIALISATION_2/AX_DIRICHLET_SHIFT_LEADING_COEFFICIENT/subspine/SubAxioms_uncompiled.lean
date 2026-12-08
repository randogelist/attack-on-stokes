import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.«main-endpoints».Endpoint_uncompiled
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Explicit AX03 sub-axiom propositions. These are ordinary theorem arguments,
not global axioms. The direct proof providers remain in supplication_01–05. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- B03.1: extract the least positive surviving coefficient of the actual
finite relation, using coefficient independence and the zero-coordinate input. -/
def AX03_SUBAX_01 : Prop :=
  LinearIndependent ℂ dirichletCoefficient →
  (∀ i, dirichletCoefficient i 0 = 0) →
  ∀ g : DirichletLIndex →₀ ℂ, g ≠ 0 →
    ∃ N : ℕ, 1 ≤ N ∧ relationCoefficient g N ≠ 0 ∧
      ∀ n : ℕ, n < N → relationCoefficient g n = 0

/-- B03.2: exact summable cubic majorant and coefficient norm comparison. -/
def AX03_SUBAX_02 : Prop :=
  ∀ g : DirichletLIndex →₀ ℂ,
    HasSum (fun n : ℕ => g.sum (fun _ z => ‖z‖) *
      (1 / (n : ℝ) ^ 3)) (relationBound g) ∧
    ∀ n : ℕ, ‖relationCoefficient g n‖ ≤
      g.sum (fun _ z => ‖z‖) * (1 / (n : ℝ) ^ 3)

/-- B03.3–B03.4: convergence and the exact shifted finite-relation sum. -/
def AX03_SUBAX_03 : Prop :=
  ∀ (g : DirichletLIndex →₀ ℂ) (r : ℕ),
    HasSum (fun n : ℕ => relationCoefficient g n / (n : ℂ) ^ (2 * r))
      (relationShift g r)

/-- B03.5–B03.6: the normalized remainder from SUBAX02 and SUBAX03,
with the zero prefix supplied by SUBAX01. -/
def AX03_SUBAX_04 : Prop :=
  AX03_SUBAX_02 →
  AX03_SUBAX_03 →
  ∀ (g : DirichletLIndex →₀ ℂ) (N : ℕ), 1 ≤ N →
    (∀ n : ℕ, n < N → relationCoefficient g n = 0) →
    ∀ r : ℕ,
      ‖(N : ℂ) ^ (2 * r) * relationShift g r -
        relationCoefficient g N‖ ≤
        relationBound g * ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ (2 * r)

/-- B03.7: geometric-limit lower bound, for the same nonzero leading index. -/
def AX03_SUBAX_05 : Prop :=
  ∀ (g : DirichletLIndex →₀ ℂ) (N : ℕ), 1 ≤ N →
    relationCoefficient g N ≠ 0 →
    (∀ r : ℕ,
      ‖(N : ℂ) ^ (2 * r) * relationShift g r -
        relationCoefficient g N‖ ≤
        relationBound g * ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ (2 * r)) →
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ‖relationCoefficient g N‖ / (2 * (N : ℝ) ^ (2 * r)) ≤
        ‖relationShift g r‖

end NumberTheory.FrontdoorSpecialisation2
