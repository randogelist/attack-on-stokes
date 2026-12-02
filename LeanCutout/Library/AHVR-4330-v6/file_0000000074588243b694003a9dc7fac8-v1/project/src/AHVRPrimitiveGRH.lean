import AHVRCharacterPrimitiveZeros
import AHVRWitnessData
import DirichletPrimitiveZeros

/-! The witness determinant and primitive functional equation put the zeros of
each primitive Dirichlet character on the critical line. -/

namespace AHVR

open CayleyGRHStrong

/-- A single spectrum for each character works for every height and displacement. -/
def CharacterDiagonalLaw {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ (ι : Type) (γ : ι → ℝ),
    (Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) ∧
    ∀ (τ a : ℝ), 0 < a → Character.amplitude χ τ a = diagonalProduct γ τ a

def PrimitiveDiagonalLaw : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → CharacterDiagonalLaw χ

def PrimitivePositiveAmplitude : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ (τ a : ℝ), 0 < a → 0 < Character.amplitude χ τ a

theorem positiveAmplitude_of_diagonalLaw (h : PrimitiveDiagonalLaw) :
    PrimitivePositiveAmplitude := by
  intro N _ χ hχ τ a ha
  obtain ⟨ι, γ, hγ, hprod⟩ := h N χ hχ
  rw [hprod τ a ha]
  exact diagonalProduct_pos hγ τ ha

private theorem excludes_right_zero (h : PrimitivePositiveAmplitude)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (s : ℂ) (hs : CompletedDirichletNontrivialZero χ s)
    (hr : (1 / 2 : ℝ) < s.re) : False := by
  have hz : χ.LFunction s = 0 :=
    (LFUNCTION_EQ_ZERO_IFF_COMPLETED_LFUNCTION_EQ_ZERO_OF_RE_POS χ hs.2.1).2 hs.1
  have hzero : Character.completion χ s = 0 :=
    Character.completion_eq_zero_of_LFunction_eq_zero hχ hs.2.1 hs.2.2 hz
  exact Character.completion_ne_zero_of_amplitude_pos
    (h N χ hχ s.im (s.re - 1 / 2) (sub_pos.mpr hr)) hzero

/-- Positivity excludes right-hand zeros. The primitive functional equation excludes
left-hand zeros by applying the same argument to the inverse character. -/
theorem primitiveGRH_of_positiveAmplitude (h : PrimitivePositiveAmplitude) :
    CayleyGRHClosure.GeneralizedRiemannHypothesis := by
  intro N _ χ hχ s hzero
  have hs := (DIRICHLET_NONTRIVIAL_ZERO_IFF_COMPLETED_DIRICHLET_NONTRIVIAL_ZERO χ s).mp hzero
  rcases lt_trichotomy s.re (1 / 2 : ℝ) with hl | he | hr
  · have hr' : (1 / 2 : ℝ) < (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact (excludes_right_zero h (χ⁻¹) (primitive_inv hχ) (1 - s)
      (PRIMITIVE_COMPLETED_NONTRIVIAL_ZERO_REFLECT hχ hs) hr').elim
  · exact he
  · exact (excludes_right_zero h χ hχ s hs hr).elim

theorem primitiveGRH_of_arithmeticHilbertVectorResolvent
    (h : ArithmeticHilbertVectorResolvent) : CayleyGRHClosure.GeneralizedRiemannHypothesis := by
  apply primitiveGRH_of_positiveAmplitude
  apply positiveAmplitude_of_diagonalLaw
  intro N _ χ hχ
  obtain ⟨ι, γ, w⟩ := h N χ hχ
  exact ⟨ι, γ, w.referenceSummable, w.determinant⟩

end AHVR
