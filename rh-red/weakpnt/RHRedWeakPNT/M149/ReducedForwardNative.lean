import RHRedWeakPNT.M149.ReducedForward
import RHRedWeakPNT.M149.ArithmeticChecks

/-!
# Reduced forward direction with the finite check supplied

This module uses Lean's native evaluator for Check.computed. The theorem
with a Boolean premise in ReducedForward and the reverse direction in
Trajectory remain independent of native evaluation.
-/

set_option autoImplicit false

namespace GPArithmetic.M149.Trajectory

theorem nonhalt_of_grh_reduced_native
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates)
    (h : DirichletLZerosOnLine) : ¬ Machine.HaltsOnBlank :=
  nonhalt_of_grh_reduced hh hp Check.computed h

theorem grh_iff_nonhalt_reduced_native
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates) :
    DirichletLZerosOnLine ↔ ¬ Machine.HaltsOnBlank :=
  ⟨nonhalt_of_grh_reduced_native hh hp, grh_of_nonhalt⟩

#print axioms Check.computed
#print axioms grh_of_nonhalt
#print axioms nonhalt_of_grh_reduced
#print axioms nonhalt_of_grh_reduced_native
#print axioms grh_iff_nonhalt_reduced_native

end GPArithmetic.M149.Trajectory
