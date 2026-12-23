import RHRedWeakPNT.M149.PrimeLimit
import RHRed.GIGAGP.M149Proof.Program
import RHRed.GIGAGP.M149Proof.Higher
import RHRed.GIGAGP.M149Proof.SmallMargins

set_option autoImplicit false
namespace GPArithmetic.M149

theorem dirichlet_of_program_nonhalt (h : ¬ Program.Halts) : DirichletLZerosOnLine :=
  dirichlet_of_allGIGA (Program.nonhalt_iff_allGIGA.mp h)

theorem comparisons_of_grid_bounds (hg : GridFormula) (hf : FiniteComparisons) :
    Comparisons := by
  intro q n hqn
  rcases le_or_gt n q with hn | hn
  · exact comparison_of_le hn
  · exact comparison_of_remaining_bounds hg higherPowerBound hf hqn.1 hn

/-- Only the forward implication uses the explicit estimate and finite checks. -/
theorem dirichlet_iff_allGIGA (hg : DirichletLZerosOnLine → GridFormula)
    (hf : FiniteComparisons) : DirichletLZerosOnLine ↔ AllGIGA :=
  ⟨fun h => comparisons_iff_allGIGA.mp (comparisons_of_grid_bounds (hg h) hf),
    dirichlet_of_allGIGA⟩

theorem dirichlet_iff_program_nonhalt (hg : DirichletLZerosOnLine → GridFormula)
    (hf : FiniteComparisons) : DirichletLZerosOnLine ↔ ¬ Program.Halts :=
  (dirichlet_iff_allGIGA hg hf).trans Program.nonhalt_iff_allGIGA.symm

#print axioms dirichlet_of_program_nonhalt
#print axioms comparisons_of_grid_bounds
#print axioms dirichlet_iff_allGIGA
#print axioms dirichlet_iff_program_nonhalt
end GPArithmetic.M149
