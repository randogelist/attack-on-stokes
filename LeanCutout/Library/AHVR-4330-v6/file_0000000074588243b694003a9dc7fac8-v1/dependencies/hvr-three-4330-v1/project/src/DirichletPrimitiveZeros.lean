import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! Nontrivial Dirichlet zeros, primitive reflection, and critical-line predicates. -/

namespace CayleyGRHClosure

/-- A nontrivial zero of the analytically continued Dirichlet L-function. -/
def DirichletNontrivialZero
    {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N)
    (s : ℂ) : Prop :=
  DirichletCharacter.LFunction χ s = 0 ∧
    0 < s.re ∧
    s.re < 1

/-- The Riemann hypothesis for one Dirichlet character. -/
def DirichletRiemannHypothesis
    {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, DirichletNontrivialZero χ s → s.re = (1 / 2 : ℝ)

/-- Standard GRH for primitive Dirichlet characters. -/
def GeneralizedRiemannHypothesis : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → DirichletRiemannHypothesis χ

end CayleyGRHClosure

namespace CayleyGRHStrong

open CayleyGRHClosure

/-- In the open right half-plane, the archimedean factor of a Dirichlet
L-function is nonzero.  This is the key analytic fact needed to transport
zeros between Mathlib's `LFunction` and `completedLFunction`. -/
theorem gammaFactor_ne_zero_of_re_pos
    {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with hχ | hχ
  · rw [hχ.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [hχ.gammaFactor_def]
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith

/-- In the open right half-plane, Mathlib's ordinary and completed Dirichlet
L-functions have exactly the same zeros. -/
theorem LFUNCTION_EQ_ZERO_IFF_COMPLETED_LFUNCTION_EQ_ZERO_OF_RE_POS
    {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = 0 ↔
      DirichletCharacter.completedLFunction χ s = 0 := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl (Complex.ne_zero_of_re_pos hs)),
    div_eq_zero_iff, or_iff_left (gammaFactor_ne_zero_of_re_pos χ hs)]

/-- A nontrivial zero expressed directly with Mathlib's completed Dirichlet
L-function. -/
def CompletedDirichletNontrivialZero
    {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) : Prop :=
  DirichletCharacter.completedLFunction χ s = 0 ∧
    0 < s.re ∧
    s.re < 1

/-- In the critical strip, the literal L-zero predicate and the literal
completed-L zero predicate coincide pointwise. -/
theorem DIRICHLET_NONTRIVIAL_ZERO_IFF_COMPLETED_DIRICHLET_NONTRIVIAL_ZERO
    {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) :
    DirichletNontrivialZero χ s ↔ CompletedDirichletNontrivialZero χ s := by
  exact and_congr_left fun hs => LFUNCTION_EQ_ZERO_IFF_COMPLETED_LFUNCTION_EQ_ZERO_OF_RE_POS χ hs.1

/-- Primitive characters remain primitive under inversion. -/
theorem primitive_inv
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) : (χ⁻¹).IsPrimitive := by
  simpa only [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv] using hχ

/-- Mathlib's genuine primitive completed-L functional equation, re-exported
as an explicit project theorem. -/
theorem PRIMITIVE_COMPLETED_LFUNCTION_FUNCTIONAL_EQUATION
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (s : ℂ) :
    DirichletCharacter.completedLFunction χ (1 - s) =
      N ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ s := by
  exact hχ.completedLFunction_one_sub s

/-- Exact zero reflection from the genuine primitive functional equation.
No nonvanishing claim for the root number is needed: the reverse implication
is obtained by applying the functional equation to the inverse character. -/
theorem PRIMITIVE_COMPLETED_ZERO_REFLECTION_IFF
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (s : ℂ) :
    DirichletCharacter.completedLFunction χ (1 - s) = 0 ↔
      DirichletCharacter.completedLFunction χ⁻¹ s = 0 := by
  constructor
  · intro h
    have hfe := (primitive_inv hχ).completedLFunction_one_sub (1 - s)
    simpa [h] using hfe
  · intro h
    have hfe := hχ.completedLFunction_one_sub s
    simpa [h] using hfe

/-- Equivalent reflected-zero orientation. -/
theorem PRIMITIVE_COMPLETED_ZERO_AT_S_IFF_INVERSE_AT_ONE_SUB
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (s : ℂ) :
    DirichletCharacter.completedLFunction χ s = 0 ↔
      DirichletCharacter.completedLFunction χ⁻¹ (1 - s) = 0 := by
  simpa using PRIMITIVE_COMPLETED_ZERO_REFLECTION_IFF hχ (1 - s)

/-- The completed nontrivial zero set is carried to the inverse character by
reflection across `s ↦ 1 - s`. -/
theorem PRIMITIVE_COMPLETED_NONTRIVIAL_ZERO_REFLECT
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) {s : ℂ}
    (hs : CompletedDirichletNontrivialZero χ s) :
    CompletedDirichletNontrivialZero χ⁻¹ (1 - s) := by
  rcases hs with ⟨hz, h0, h1⟩
  refine ⟨(PRIMITIVE_COMPLETED_ZERO_AT_S_IFF_INVERSE_AT_ONE_SUB hχ s).1 hz, ?_, ?_⟩
  · simp only [Complex.sub_re, Complex.one_re]
    linarith
  · simp only [Complex.sub_re, Complex.one_re]
    linarith

/-- The literal textbook Dirichlet-GRH statement: every nontrivial zero of the
L-function of every Dirichlet character (primitive or imprimitive) in the open
critical strip lies on the critical line.  There is no primitivity hypothesis
in this definition. -/
def TextbookGeneralizedRiemannHypothesis : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    DirichletRiemannHypothesis χ

end CayleyGRHStrong
