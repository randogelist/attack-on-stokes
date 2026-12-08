import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.supplication_01.Dedekind_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.supplication_02.CoefficientHom_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.supplication_03.RelationWitness_uncompiled

/-! AX01 public endpoint. Original theorem and adapter names preserved.
Concrete readouts use AX02; no AX03 import. Initial uncompiled source. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

theorem AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE
    (M I F : Type*) [MulOneClass M] [CommRing F] [IsDomain F]
    (f : I → M →* F) (hf : Function.Injective f) :
    LinearIndependent F (fun i => (f i : M → F)) :=
  ax01_dedekind_independence M I F f hf

theorem AX01_DIRICHLET_COEFFICIENT_LINEAR_INDEPENDENCE
    (h : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION) :
    LinearIndependent ℂ dirichletCoefficient :=
  ax01_concrete_independence h

theorem AX01_POSITIVE_RELATION_WITNESS
    (h : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION)
    (g : DirichletLIndex →₀ ℂ) (hg : g ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧
      g.sum (fun i z => z * dirichletCoefficient i n) ≠ 0 :=
  ax01_positive_relation_witness h g hg

end NumberTheory.FrontdoorSpecialisation2
