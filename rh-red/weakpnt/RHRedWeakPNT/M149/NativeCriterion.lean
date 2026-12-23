import RHRedWeakPNT.M149.Reduction
import RHRedWeakPNT.M149.ArithmeticChecks

/-!
The supplementary endpoints depend on native evaluation of the finite
range. The reverse implication and machine simulation in Closure and Tape
are independent of this evaluation.
-/
set_option autoImplicit false
namespace GPArithmetic.M149

theorem dirichlet_iff_allGIGA_native
    (hh : HadamardIdentity) (hc : CharacterEstimates) (hp : PerronEstimates) :
    DirichletLZerosOnLine ↔ AllGIGA :=
  dirichlet_iff_allGIGA_of_estimates hh hc hp Check.computed

theorem blank_nonhalt_iff_dirichlet_native
    (hh : HadamardIdentity) (hc : CharacterEstimates) (hp : PerronEstimates) :
    (¬ Machine.HaltsOnBlank) ↔ DirichletLZerosOnLine :=
  blank_nonhalt_iff_dirichlet_of_estimates hh hc hp Check.computed

/-- The remaining explicit-formula inputs are used only for the forward implication. -/
theorem dirichlet_iff_blank_nonhalt
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates) :
    DirichletLZerosOnLine ↔ ¬ Machine.HaltsOnBlank :=
  (blank_nonhalt_iff_dirichlet_of_identities hh hp Check.computed).symm

theorem dirichlet_iff_giga_instances
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates) :
    DirichletLZerosOnLine ↔ AllGIGA :=
  (dirichlet_iff_blank_nonhalt hh hp).trans Machine.blank_nonhalt_iff_allGIGA

#print axioms characterEstimates
#print axioms dirichlet_iff_blank_nonhalt
#print axioms dirichlet_iff_giga_instances
#print axioms Machine.blank_nonhalt_iff_allGIGA
#print axioms dirichlet_of_blank_nonhalt
#print axioms blank_nonhalt_iff_dirichlet_of_estimates
#print axioms dirichlet_iff_allGIGA_native
#print axioms blank_nonhalt_iff_dirichlet_native
end GPArithmetic.M149
