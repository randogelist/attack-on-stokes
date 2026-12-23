import EvenBase
import M149.AnalyticReduction
namespace M149.Anchored
theorem converse (s : DirichletLZerosOnLine → Supply) :
    DirichletLZerosOnLine → Nonhalting :=
  fun h => nonhalting_of_explicit_estimate (grid (s h))

theorem equivalence (s : DirichletLZerosOnLine → Supply) :
    Nonhalting ↔ DirichletLZerosOnLine :=
  ⟨dirichlet_of_nonhalting, converse s⟩

#print axioms recover
#print axioms grid
#print axioms equivalence
end M149.Anchored
