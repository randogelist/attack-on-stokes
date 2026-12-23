import EvenIff
import Supply

/-!
M149 on the blank tape. The forward proof takes the literal open-strip
statement as its only hypothesis. The reverse proof uses the machine
comparisons and the prime number theorem in arithmetic progressions.
Only the final two corollaries select the compact GRH proof.
-/
set_option autoImplicit false

namespace M149
open Anchored

theorem iff_of_finite (finite : Bounded.checkAll = true) :
    Nonhalting ↔ DirichletLZerosOnLine :=
  equivalence_of_bounds grid_of_grh finite

theorem nonhalting_of_dirichlet (h : DirichletLZerosOnLine) : Nonhalting :=
  nonhalting_of_explicit_estimate (grid_of_grh h)

theorem nonhalting_iff_grh : Nonhalting ↔ DirichletLZerosOnLine :=
  ⟨dirichlet_of_nonhalting, nonhalting_of_dirichlet⟩

theorem blank_iff_grh : (¬ Halts blank) ↔ DirichletLZerosOnLine :=
  nonhalting_iff_grh

theorem nonhalting : Nonhalting :=
  nonhalting_of_dirichlet _root_.LFunction_eq_zero_re

theorem blank_never_halts (k : ℕ) : (run k blank).q ≠ 149 :=
  fun hk => nonhalting ⟨k,hk⟩

#print axioms M149.Anchored.grid_of_grh
#print axioms M149.iff_of_finite
#print axioms M149.dirichlet_of_nonhalting
#print axioms M149.nonhalting_of_dirichlet
#print axioms M149.nonhalting_iff_grh
#print axioms M149.blank_iff_grh
#print axioms _root_.LFunction_eq_zero_re
#print axioms M149.nonhalting
#print axioms M149.blank_never_halts

end M149
