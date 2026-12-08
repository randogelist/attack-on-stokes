import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled

/-! Prepared AX interface; all research inputs are explicit propositions.
Native elaboration and proof verification have not been performed. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- Actual Dirichlet coefficient at a natural number; the zero
coefficient is zero since the exponent is positive. -/
def dirichletCoefficient (i : DirichletLIndex) (n : ℕ) : ℂ :=
  i.primitive.character (n : ZMod i.primitive.modulus) /
    (n : ℂ) ^ (2 * i.weight + 1)

/-- The concrete coefficient family meets the hypotheses of AX01.
Primitivity and the positive odd weight are already in DirichletLIndex. -/
structure AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION : Prop where
  zero : ∀ i, dirichletCoefficient i 0 = 0
  one : ∀ i, dirichletCoefficient i 1 = 1
  mul : ∀ i m n,
    dirichletCoefficient i (m * n) =
      dirichletCoefficient i m * dirichletCoefficient i n
  injective : Function.Injective dirichletCoefficient

end NumberTheory.FrontdoorSpecialisation2
