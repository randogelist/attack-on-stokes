import AHVRForward
import AHVRSelfAdjoint
import AHVRODE

namespace AHVR

open scoped Classical

variable {N : ℕ} [NeZero N]

/-- One self-adjoint diagonal realization for the entire arithmetic amplitude of χ.
The reference trace uses the canonical orthonormal basis of the occurrence space.
Its two-sided resolvent is identified in `shiftedMultiplication_resolvent` and
`resolvent_shiftedMultiplication`. -/
structure CharacterWitness (χ : DirichletCharacter ℂ N) (ι : Type) (γ : ι → ℝ) : Prop where
  selfAdjoint : IsSelfAdjoint (maximalMultiplication γ)
  referenceSummable : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)
  referenceCoordinates : ∀ (v : OccurrenceSpace ι) (i : ι),
    resolventGram γ 0 zero_lt_one v i = (((1 : ℝ) / (1 + (γ i) ^ 2)) : ℂ) * v i
  referenceTrace : HasSum (fun i => RCLike.re (inner ℂ
    (lp.single 2 i 1 : OccurrenceSpace ι)
    (resolventGram γ 0 zero_lt_one (lp.single 2 i 1)))) (resolventTrace γ 0 1)
  normalized : ∀ τ, Character.amplitude χ τ 1 = 1
  determinant : ∀ τ a, 0 < a → Character.amplitude χ τ a = diagonalProduct γ τ a
  ode : ∀ τ a (ha : 0 < a), HasDerivAt (Character.amplitude χ τ)
    (2 * a * (∑' i, ‖diagonalResolvent γ τ ha (lp.single 2 i 1)‖ ^ 2) *
      Character.amplitude χ τ a) a

/-- A single Hilbert space and a single self-adjoint multiplication operator per
primitive character suffice for every vertical translate and positive width. -/
def ArithmeticHilbertVectorResolvent : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∃ (ι : Type) (γ : ι → ℝ), CharacterWitness χ ι γ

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

/-- The all-character forward route explicitly requires the nonprincipal analytic input. -/
theorem arithmeticHilbertVectorResolvent_of_nonprincipal_expansions
    (supply : NonprincipalDivisorSupply) : ArithmeticHilbertVectorResolvent := by
  intro N _ χ hχ
  obtain ⟨ι, γ, hγ⟩ := primitive_poisson_of_nonprincipal_expansions supply χ hχ
  exact ⟨ι, γ, characterWitness_of_poisson hγ⟩

theorem textbookGRH_of_arithmeticHilbertVectorResolvent
    (h : ArithmeticHilbertVectorResolvent) : CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis := by
  apply textbookGRH_of_diagonalLaw
  intro N _ χ hχ
  obtain ⟨ι, γ, hγ⟩ := h N χ hχ
  exact ⟨ι, γ, hγ.referenceSummable, hγ.determinant⟩

end AHVR
