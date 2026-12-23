import RHRedWeakPNT.M149.Main
import RHRed.GIGAGP.M149Proof.Simulation
import RHRed.GIGAGP.M149Proof.Copy
import RHRed.GIGAGP.M149Proof.TrialTail
import RHRed.GIGAGP.M149Proof.Weights

set_option autoImplicit false
namespace GPArithmetic.M149

/-- Only the tape routines are needed for this implication. -/
theorem dirichlet_of_machine_nonhalt (m : Machine.ImplementsPasses)
    (h : ¬ Machine.HaltsOnBlank) : DirichletLZerosOnLine :=
  dirichlet_of_allGIGA ((Machine.nonhalt_iff_allGIGA m).mp h)

theorem dirichlet_iff_machine_nonhalt (m : Machine.ImplementsPasses)
    (hg : DirichletLZerosOnLine → GridFormula) (hf : FiniteComparisons) :
    DirichletLZerosOnLine ↔ ¬ Machine.HaltsOnBlank :=
  (dirichlet_iff_allGIGA hg hf).trans (Machine.nonhalt_iff_allGIGA m).symm

#print axioms dirichlet_of_allGIGA
#print axioms Program.nonhalt_iff_allGIGA
#print axioms dirichlet_of_machine_nonhalt
#print axioms dirichlet_iff_machine_nonhalt
end GPArithmetic.M149
