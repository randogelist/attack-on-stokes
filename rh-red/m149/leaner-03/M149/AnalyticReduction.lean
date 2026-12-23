import M149
import M149.ZeroFormula

namespace M149
set_option autoImplicit false

theorem conditional_kernel (hh : HadamardIdentity)
    (hp : DirichletLZerosOnLine → PerronEstimates)
    (finite : Bounded.checkAll = true) :
    Nonhalting ↔ DirichletLZerosOnLine :=
  equivalence_of_bounds (sufficient hh hp) finite

theorem conditional_equivalence (hh : HadamardIdentity)
    (hp : DirichletLZerosOnLine → PerronEstimates) :
    Nonhalting ↔ DirichletLZerosOnLine :=
  conditional_kernel hh hp Bounded.cert

#print axioms conditional_kernel
#print axioms conditional_equivalence
end M149
