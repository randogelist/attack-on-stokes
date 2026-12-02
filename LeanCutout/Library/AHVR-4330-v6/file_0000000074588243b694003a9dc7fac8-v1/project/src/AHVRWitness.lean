import AHVRDiagonalGRH
import AHVRPoisson
import AHVRSelfAdjoint

namespace AHVR

open scoped Classical

variable {N : ℕ} [NeZero N]

theorem characterWitness_of_poisson {ι : Type} {γ : ι → ℝ} {χ : DirichletCharacter ℂ N}
    (h : PoissonIdentity χ γ) : CharacterWitness χ ι γ where
  selfAdjoint := maximalMultiplication_isSelfAdjoint γ
  referenceSummable := spectrum_summable_of_poisson h
  referenceCoordinates := referenceGram_apply γ
  referenceTrace := resolventGram_diagonal_hasSum (spectrum_summable_of_poisson h) 0 zero_lt_one
  normalized := Character.amplitude_one χ
  determinant := amplitude_eq_product_of_poisson h
  ode := amplitude_hilbertSchmidt_ode_of_poisson h

/-- The ordinary xi specialization uses the actual multiplicity-indexed zero family. -/
theorem principal_character_ahvr :
    CharacterWitness (1 : DirichletCharacter ℂ 1) _ xiOrdinate :=
  characterWitness_of_poisson principal_poisson_identity

theorem textbookGRH_of_arithmeticHilbertVectorResolvent
    (h : ArithmeticHilbertVectorResolvent) : CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis := by
  apply textbookGRH_of_diagonalLaw
  intro N _ χ hχ
  obtain ⟨ι, γ, hγ⟩ := h N χ hχ
  exact ⟨ι, γ, hγ.referenceSummable, hγ.determinant⟩

end AHVR
