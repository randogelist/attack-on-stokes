import RHRedWeakPNT.M149.Reduction
import RHRedWeakPNT.M149.Trajectory

/-!
# Reduced forward direction for the physical M149 table

Apply the two analytic inputs to the grid, then use the soundness of the
finite scan. The machine argument uses the verified trajectory and its
strict comparison. No native evaluator is imported by this module.
-/

set_option autoImplicit false

namespace GPArithmetic.M149.Trajectory

/-- Under GRH the reduced grid estimate and the finite scan cover every
admissible comparison. The character bounds are supplied by Reduction. -/
theorem comparisons_of_grh_reduced
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates)
    (checks : Check.allRows = true) (h : DirichletLZerosOnLine) :
    Comparisons :=
  comparisons_of_grid_bounds (gridFormula_of_identities hh hp h)
    (Check.finiteComparisons checks)

/-- GRH rules out every strict reversal on the physical blank-tape run. -/
theorem nonhalt_of_grh_reduced
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates)
    (checks : Check.allRows = true) (h : DirichletLZerosOnLine) :
    ¬ Machine.HaltsOnBlank := by
  intro halt
  obtain ⟨q, n, hqn, bad⟩ := halt_iff_violation.mp halt
  exact (Nat.not_lt_of_ge (comparisons_of_grh_reduced hh hp checks h q n hqn)) bad

/-- Only the forward direction uses the reduction and finite check. -/
theorem grh_iff_nonhalt_reduced
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates)
    (checks : Check.allRows = true) :
    DirichletLZerosOnLine ↔ ¬ Machine.HaltsOnBlank :=
  ⟨nonhalt_of_grh_reduced hh hp checks, grh_of_nonhalt⟩

#print axioms characterEstimates
#print axioms gridFormula_of_identities
#print axioms Check.finiteComparisons
#print axioms halt_iff_violation
#print axioms grh_of_nonhalt
#print axioms comparisons_of_grh_reduced
#print axioms nonhalt_of_grh_reduced
#print axioms grh_iff_nonhalt_reduced

end GPArithmetic.M149.Trajectory
