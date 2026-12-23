import M149.Result
import M149.NativeCert

namespace M149

theorem bounded_products : FiniteComparisons := Bounded.checked Bounded.cert

theorem nonhalting_of_explicit_estimate (hg : GridFormula) : Nonhalting :=
  nonhalting_of_grid hg Bounded.cert

/-- The outstanding analytic implication is an explicit hypothesis. -/
theorem nonhalting_iff_dirichlet (explicit : DirichletLZerosOnLine → GridFormula) :
    Nonhalting ↔ DirichletLZerosOnLine :=
  equivalence_of_bounds explicit Bounded.cert

#print axioms blank_iff_comparisons
#print axioms dirichlet_of_nonhalting
#print axioms bounded_products
#print axioms nonhalting_iff_dirichlet
end M149
