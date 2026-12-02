import AHVRCharacterAmplitude
import AHVRHadamard
import AHVRSelfAdjoint

namespace AHVR

open scoped Classical
variable {N : ℕ} [NeZero N]

/-- A character-specific arithmetic identity with its convergence assertion. -/
def PoissonIdentity {ι : Type*} (χ : DirichletCharacter ℂ N) (γ : ι → ℝ) : Prop :=
  ∀ (τ a : ℝ), 0 < a →
    HasSum (fun i => a / ((τ - γ i) ^ 2 + a ^ 2)) (characterResponse χ (chart a τ)).re

theorem spectrum_summable_of_poisson {ι : Type*} {χ : DirichletCharacter ℂ N}
    {γ : ι → ℝ} (h : PoissonIdentity χ γ) :
    Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2) := by
  simpa only [zero_sub, neg_sq, one_pow, add_comm (1 : ℝ)] using
    (h 0 1 zero_lt_one).summable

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

/-- The diagonal product of a witness excludes zeros of the completion to the
right of the critical line. -/
theorem CharacterWitness.completion_ne_zero_right {χ : DirichletCharacter ℂ N}
    {ι : Type} {γ : ι → ℝ} (w : CharacterWitness χ ι γ) {s : ℂ}
    (hs : (1 / 2 : ℝ) < s.re) : Character.completion χ s ≠ 0 := by
  let a := s.re - 1 / 2
  have ha : 0 < a := sub_pos.mpr hs
  have hpoint : Character.point s.im a = s := by
    apply Complex.ext
    · change 1 / 2 + (s.re - 1 / 2) = s.re
      ring
    · rfl
  have hpos := diagonalProduct_pos w.referenceSummable s.im ha
  rw [← w.determinant s.im a ha] at hpos
  intro hz
  simp [Character.amplitude, hpoint, hz] at hpos

end AHVR
