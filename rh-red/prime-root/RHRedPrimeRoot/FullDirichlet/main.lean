import RHRedPrimeRoot.FullDirichlet.Spine.ChangeLevel
import RHRedPrimeRoot.HigherDirichlet.main

/-!
The full endpoint ranges over all characters at every positive modulus.
Only the RH-to-primitive step uses the existing higher-conductor arithmetic.
-/

set_option autoImplicit false

namespace RHRedPrimeRoot.FullDirichlet

theorem primitive_iff_full :
    PrimitiveDirichletLZerosOnLine ↔ DirichletLZerosOnLine :=
  ⟨Spine.full_of_primitive, Spine.primitive_of_full⟩

theorem RH_to_full (hr : _root_.RiemannHypothesis) : DirichletLZerosOnLine :=
  Spine.full_of_primitive (RHRedPrimeRoot.HigherDirichlet.RH_iff_primitive.mp hr)

theorem full_to_RH (hd : DirichletLZerosOnLine) : _root_.RiemannHypothesis :=
  RHRedPrimeRoot.HigherDirichlet.Spine.rh_of_primitive (Spine.primitive_of_full hd)

/-- Mathlib RH and the open-strip statement for all Dirichlet characters. -/
theorem RH_iff_full :
    _root_.RiemannHypothesis ↔ DirichletLZerosOnLine :=
  ⟨RH_to_full, full_to_RH⟩

#print axioms Spine.changeLevel_zero_iff
#print axioms primitive_iff_full
#print axioms RH_to_full
#print axioms full_to_RH
#print axioms RH_iff_full

end RHRedPrimeRoot.FullDirichlet
