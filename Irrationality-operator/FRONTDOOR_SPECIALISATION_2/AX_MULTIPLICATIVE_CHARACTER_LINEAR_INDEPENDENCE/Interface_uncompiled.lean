import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.Interface_uncompiled
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# AX01: Dedekind linear independence of multiplicative characters

This reusable input is discharged by Mathlib's
`linearIndependent_monoidHom`. It is not a research
hypothesis in the top-level specialization theorem.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Package the concrete Dirichlet coefficient functions as monoid homomorphisms. -/
noncomputable def dirichletCoefficientHom
    (h : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION) :
    DirichletLIndex → ℕ →* ℂ :=
  fun i =>
    { toFun := dirichletCoefficient i
      map_one' := h.one i
      map_mul' := h.mul i }

/-- The homomorphism family is injective because its underlying coefficient
functions are injective as an indexed family. -/
theorem dirichletCoefficientHom_injective
    (h : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION) :
    Function.Injective (dirichletCoefficientHom h) := by
  intro i j hij
  apply h.injective
  funext n
  exact congrArg (fun f : ℕ →* ℂ => f n) hij

/-- Distinct unital multiplicative functions into a field are linearly
independent. This is the existing Dedekind theorem from Mathlib. -/
theorem AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE
    (M I F : Type*) [MulOneClass M] [CommRing F] [IsDomain F]
    (f : I → M →* F) (hf : Function.Injective f) :
    LinearIndependent F (fun i => (f i : M → F)) := by
  exact (_root_.linearIndependent_monoidHom M F).comp f hf

end NumberTheory.FrontdoorSpecialisation2
