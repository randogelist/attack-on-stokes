import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.«main-endpoints».Endpoint_uncompiled

/-! Explicit elementary inputs for the AX01 conditional subspine.
They are propositions, not global axioms. The concrete coefficient family
is exactly the existing FDSP2 definition, including the zero coefficient.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

def AX01_SUBAX_01_ONE : Prop :=
  ∀ i : DirichletLIndex, dirichletCoefficient i 1 = 1

def AX01_SUBAX_02_MUL : Prop :=
  ∀ (i : DirichletLIndex) (m n : ℕ),
    dirichletCoefficient i (m * n) =
      dirichletCoefficient i m * dirichletCoefficient i n

def AX01_SUBAX_03_INJECTIVE : Prop :=
  Function.Injective dirichletCoefficient

def AX01_SUBAX_04_ZERO : Prop :=
  ∀ i : DirichletLIndex, dirichletCoefficient i 0 = 0

/-- Assemble the exact existing AX02 interface from its four atomic laws. -/
theorem ax01_coefficient_separation_of_subaxioms
    (hOne : AX01_SUBAX_01_ONE)
    (hMul : AX01_SUBAX_02_MUL)
    (hInj : AX01_SUBAX_03_INJECTIVE)
    (hZero : AX01_SUBAX_04_ZERO) :
    AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION :=
  ⟨hZero, hOne, hMul, hInj⟩

end NumberTheory.FrontdoorSpecialisation2
