import RHRedWeakPNT.M149.Main
import RHRed.GIGAGP.M149Proof.Tape
import RHRed.GIGAGP.M149Proof.Scan
import RHRedWeakPNT.M149.ZeroFormula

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

theorem dirichlet_iff_allGIGA_of_estimates
    (hh : HadamardIdentity) (hc : CharacterEstimates) (hp : PerronEstimates)
    (checks : Check.allRows = true) : DirichletLZerosOnLine ↔ AllGIGA :=
  dirichlet_iff_allGIGA (gridFormula_of_dirichlet hh hc hp) (Check.finiteComparisons checks)

theorem dirichlet_of_blank_nonhalt (h : ¬ Machine.HaltsOnBlank) :
    DirichletLZerosOnLine :=
  dirichlet_of_allGIGA (Machine.blank_nonhalt_iff_allGIGA.mp h)

theorem blank_halts_of_not_dirichlet (h : ¬ DirichletLZerosOnLine) :
    Machine.HaltsOnBlank := by
  exact Classical.byContradiction fun hn => h (dirichlet_of_blank_nonhalt hn)

theorem blank_nonhalt_iff_dirichlet_of_estimates
    (hh : HadamardIdentity) (hc : CharacterEstimates) (hp : PerronEstimates)
    (checks : Check.allRows = true) : (¬ Machine.HaltsOnBlank) ↔ DirichletLZerosOnLine :=
  Machine.blank_nonhalt_iff_allGIGA.trans (dirichlet_iff_allGIGA_of_estimates hh hc hp checks).symm

#print axioms Machine.blank_nonhalt_iff_allGIGA
#print axioms dirichlet_of_blank_nonhalt
#print axioms blank_halts_of_not_dirichlet
#print axioms blank_nonhalt_iff_dirichlet_of_estimates
#print axioms dirichlet_iff_allGIGA_of_estimates
#print axioms dirichlet_of_allGIGA
#print axioms Program.nonhalt_iff_allGIGA
#print axioms dirichlet_of_machine_nonhalt
#print axioms dirichlet_iff_machine_nonhalt
end GPArithmetic.M149
