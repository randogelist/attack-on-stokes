import RHRedPrimeRoot.HigherDirichlet.Spine.Arithmetic

/-!
The project radial estimate supplies the higher-conductor part independently
of classical RH. Classical RH handles the primitive character at level one.
-/

set_option autoImplicit false

namespace RHRedPrimeRoot.HigherDirichlet

/-- Exact separation of the two conductor ranges. -/
theorem primitive_iff_rh_and_higher :
    PrimitiveDirichletLZerosOnLine ↔ _root_.RiemannHypothesis ∧ HigherDirichletGRH :=
  Spine.primitive_iff_split

/-- Arithmetic input at level 18480 q, before specialization to level 18480. -/
theorem higher_from_radial : HigherDirichletGRH :=
  Spine.higher_of_scaled (fun q _ => Spine.scaled_from_radial q)

/-- The requested implication. The stronger radial input discharges its conclusion. -/
theorem RH_to_higher (_hr : _root_.RiemannHypothesis) : HigherDirichletGRH :=
  higher_from_radial

/-- At conductor one the forward map uses the supplied RH hypothesis. -/
theorem RH_iff_primitive :
    _root_.RiemannHypothesis ↔ PrimitiveDirichletLZerosOnLine :=
  ⟨fun hr => primitive_iff_rh_and_higher.mpr ⟨hr, higher_from_radial⟩,
    Spine.rh_of_primitive⟩

#print axioms primitive_iff_rh_and_higher
#print axioms higher_from_radial
#print axioms RH_to_higher
#print axioms RH_iff_primitive

end RHRedPrimeRoot.HigherDirichlet
