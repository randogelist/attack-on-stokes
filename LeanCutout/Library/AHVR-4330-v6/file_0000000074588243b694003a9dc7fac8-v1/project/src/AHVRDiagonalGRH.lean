import AHVRCharacterPrimitiveZeros
import AHVRWitnessData
import DirichletGRHArithmetic

/-! The reverse implication uses the primitive functional equation and induction of
Dirichlet characters. Its input is positivity of the actual normalized completion. -/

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
  have hp : Character.point s.im (s.re - 1 / 2) = s := by
    apply Complex.ext
    · change 1 / 2 + (s.re - 1 / 2) = s.re
      ring
    · rfl
  have hz : χ.LFunction s = 0 :=
    (LFUNCTION_EQ_ZERO_IFF_COMPLETED_LFUNCTION_EQ_ZERO_OF_RE_POS χ hs.2.1).2 hs.1
  have hzero : Character.completion χ s = 0 :=
    Character.completion_eq_zero_of_LFunction_eq_zero hχ hs.2.1 hs.2.2 hz
  have hpos := h N χ hχ s.im (s.re - 1 / 2) (sub_pos.mpr hr)
  have hamp : Character.amplitude χ s.im (s.re - 1 / 2) = 0 := by
    unfold Character.amplitude
    rw [hp, hzero, Complex.normSq_zero, zero_div]
  exact (ne_of_gt hpos) hamp

/-- Positivity excludes right-hand zeros. The primitive functional equation excludes
left-hand zeros by applying the same argument to the inverse character. -/
theorem textbookGRH_of_positiveAmplitude (h : PrimitivePositiveAmplitude) :
    TextbookGeneralizedRiemannHypothesis := by
  apply GRH_IMPLIES_TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS
  apply COMPLETED_GRH_IFF_GRH.mp
  intro N _ χ hχ s hs
  rcases lt_trichotomy s.re (1 / 2 : ℝ) with hl | he | hr
  · have hr' : (1 / 2 : ℝ) < (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact (excludes_right_zero h (χ⁻¹) (primitive_inv hχ) (1 - s)
      (PRIMITIVE_COMPLETED_NONTRIVIAL_ZERO_REFLECT hχ hs) hr').elim
  · exact he
  · exact (excludes_right_zero h χ hχ s hs hr).elim

theorem textbookGRH_of_diagonalLaw (h : PrimitiveDiagonalLaw) :
    TextbookGeneralizedRiemannHypothesis :=
  textbookGRH_of_positiveAmplitude (positiveAmplitude_of_diagonalLaw h)

theorem textbookGRH_of_arithmeticHilbertVectorResolvent
    (h : ArithmeticHilbertVectorResolvent) : CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis := by
  apply textbookGRH_of_diagonalLaw
  intro N _ χ hχ
  obtain ⟨ι, γ, hγ⟩ := h N χ hχ
  exact ⟨ι, γ, hγ.referenceSummable, hγ.determinant⟩

end AHVR
