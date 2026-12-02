import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Normed.Ring.Finite

/-! Zeros of completed, primitive and imprimitive Dirichlet L-functions. -/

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
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    simpa using hs
  have hΓ : DirichletCharacter.gammaFactor χ s ≠ 0 :=
    gammaFactor_ne_zero_of_re_pos χ hs
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)]
  constructor
  · intro h
    exact (div_eq_zero_iff.mp h).resolve_right hΓ
  · intro h
    simp [h]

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
  constructor
  · rintro ⟨hz, h0, h1⟩
    exact ⟨(LFUNCTION_EQ_ZERO_IFF_COMPLETED_LFUNCTION_EQ_ZERO_OF_RE_POS χ h0).1 hz,
      h0, h1⟩
  · rintro ⟨hz, h0, h1⟩
    exact ⟨(LFUNCTION_EQ_ZERO_IFF_COMPLETED_LFUNCTION_EQ_ZERO_OF_RE_POS χ h0).2 hz,
      h0, h1⟩

/-- The critical-line statement for the actual completed Dirichlet L-function. -/
def CompletedDirichletRiemannHypothesis
    {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, CompletedDirichletNontrivialZero χ s → s.re = (1 / 2 : ℝ)

/-- Completion does not change the Dirichlet RH statement. -/
theorem COMPLETED_DIRICHLET_RH_IFF_DIRICHLET_RH
    {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    CompletedDirichletRiemannHypothesis χ ↔
      DirichletRiemannHypothesis χ := by
  constructor
  · intro h s hs
    exact h s
      ((DIRICHLET_NONTRIVIAL_ZERO_IFF_COMPLETED_DIRICHLET_NONTRIVIAL_ZERO χ s).1 hs)
  · intro h s hs
    exact h s
      ((DIRICHLET_NONTRIVIAL_ZERO_IFF_COMPLETED_DIRICHLET_NONTRIVIAL_ZERO χ s).2 hs)

/-- GRH stated directly for the actual completed primitive Dirichlet L-functions. -/
def CompletedGeneralizedRiemannHypothesis : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → CompletedDirichletRiemannHypothesis χ

/-- The completed-L formulation is exactly the existing Dirichlet GRH. -/
theorem COMPLETED_GRH_IFF_GRH :
    CompletedGeneralizedRiemannHypothesis ↔ GeneralizedRiemannHypothesis := by
  constructor
  · intro h N _ χ hχ
    exact (COMPLETED_DIRICHLET_RH_IFF_DIRICHLET_RH χ).1 (h N χ hχ)
  · intro h N _ χ hχ
    exact (COMPLETED_DIRICHLET_RH_IFF_DIRICHLET_RH χ).2 (h N χ hχ)

/-- Primitive characters remain primitive under inversion. -/
theorem primitive_inv
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) : (χ⁻¹).IsPrimitive := by
  change DirichletCharacter.conductor χ⁻¹ = N
  rw [DirichletCharacter.conductor_inv]
  change DirichletCharacter.conductor χ = N at hχ
  exact hχ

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

/-- A complex Dirichlet-character value has norm at most one.  If it is
nonzero then it comes from the finite unit group `(ZMod N)ˣ`, hence has finite
multiplicative order and therefore norm exactly one. -/
theorem DIRICHLET_CHARACTER_NORM_APPLY_LE_ONE
    {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖χ n‖ ≤ 1 := by
  by_cases hzero : χ n = 0
  · simp [hzero]
  · have hcopZ : IsCoprime (n : ℤ) (N : ℤ) := by
      apply (χ.apply_ne_zero_iff (n : ℤ)).1
      simpa using hzero
    have hcop : n.Coprime N := by
      exact_mod_cast hcopZ
    have hu : IsUnit (n : ZMod N) :=
      (ZMod.isUnit_iff_coprime n N).2 hcop
    rw [χ.toUnitHom_eq_char' hu]
    have hfinDom : IsOfFinOrder hu.unit :=
      isOfFinOrder_of_finite hu.unit
    have hfinUnits : IsOfFinOrder ((MulChar.toUnitHom χ) hu.unit) :=
      (MulChar.toUnitHom χ).isOfFinOrder hfinDom
    have hfinVal : IsOfFinOrder
        ((↑((MulChar.toUnitHom χ) hu.unit)) : ℂ) :=
      (Units.isOfFinOrder_val).2 hfinUnits
    exact le_of_eq hfinVal.norm_eq_one

/-- The finite Euler factors introduced by changing the level of a Dirichlet
character cannot vanish in the open right half-plane.  Their possible zeros
all lie on `Re(s)=0`. -/
theorem DIRICHLET_CHANGE_LEVEL_EULER_FACTOR_NE_ZERO_OF_RE_POS
    {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro hzero
  have hmul : χ p * (p : ℂ) ^ (-s) = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hnormEq : ‖χ p‖ * ‖(p : ℂ) ^ (-s)‖ = 1 := by
    have h := congrArg norm hmul
    simpa using h
  have hχnorm : ‖χ p‖ ≤ 1 :=
    DIRICHLET_CHARACTER_NORM_APPLY_LE_ONE χ p
  have hpowlt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast hp.one_lt
    · simp only [Complex.neg_re]
      linarith
  have hprodlt : ‖χ p‖ * ‖(p : ℂ) ^ (-s)‖ < 1 := by
    calc
      ‖χ p‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ :=
        mul_le_mul_of_nonneg_right hχnorm (norm_nonneg _)
      _ < 1 := by simpa using hpowlt
  linarith

/-- Hence the entire finite Euler product in Mathlib's `LFunction_changeLevel`
formula is nonzero throughout `Re(s)>0`. -/
theorem DIRICHLET_CHANGE_LEVEL_EULER_PRODUCT_NE_ZERO_OF_RE_POS
    {M N : ℕ} [NeZero M] [NeZero N]
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re) :
    (∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-s))) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hpMem
  exact DIRICHLET_CHANGE_LEVEL_EULER_FACTOR_NE_ZERO_OF_RE_POS χ
    (Nat.prime_of_mem_primeFactors hpMem) hs

/-- A zero of an arbitrary Dirichlet L-function in the open right half-plane
is already a zero of the L-function of its associated primitive character.
This is the load-bearing primitive-reduction lemma for the textbook GRH
wrapper. -/
theorem LFUNCTION_ZERO_IMPLIES_PRIMITIVE_LFUNCTION_ZERO_IN_CRITICAL_STRIP
    {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) [NeZero χ.conductor] {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) :
    DirichletCharacter.LFunction χ.primitiveCharacter s = 0 := by
  have hs_ne_one : s ≠ 1 := by
    intro h
    subst s
    norm_num at hs1
  have hchange := DirichletCharacter.LFunction_changeLevel
    χ.conductor_dvd_level χ.primitiveCharacter (s := s) (Or.inr hs_ne_one)
  rw [χ.changeLevel_primitiveCharacter] at hchange
  have hprod :
      (∏ p ∈ N.primeFactors,
        (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))) ≠ 0 :=
    DIRICHLET_CHANGE_LEVEL_EULER_PRODUCT_NE_ZERO_OF_RE_POS
      (N := N) χ.primitiveCharacter hs0
  rw [hz] at hchange
  have hmul :
      DirichletCharacter.LFunction χ.primitiveCharacter s *
        (∏ p ∈ N.primeFactors,
          (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))) = 0 :=
    hchange.symm
  rcases mul_eq_zero.mp hmul with hprim | hfactor
  · exact hprim
  · exact (hprod hfactor).elim

/-- The primitive-character GRH already formalized in the project implies the
literal textbook statement for every Dirichlet character. -/
theorem GRH_IMPLIES_TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS :
    GeneralizedRiemannHypothesis → TextbookGeneralizedRiemannHypothesis := by
  intro hGRH N _ χ s hs
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprimZero : DirichletCharacter.LFunction χ.primitiveCharacter s = 0 :=
    LFUNCTION_ZERO_IMPLIES_PRIMITIVE_LFUNCTION_ZERO_IN_CRITICAL_STRIP
      χ hs.2.1 hs.2.2 hs.1
  have hprimRH : DirichletRiemannHypothesis χ.primitiveCharacter :=
    hGRH χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  exact hprimRH s ⟨hprimZero, hs.2.1, hs.2.2⟩

/-- Conversely the all-character textbook formulation trivially contains the
primitive-character formulation as a special case. -/
theorem TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS_IMPLIES_GRH :
    TextbookGeneralizedRiemannHypothesis → GeneralizedRiemannHypothesis := by
  intro hText N _ χ _hχ
  exact hText N χ

/-- Closed equivalence between the literal all-Dirichlet-character textbook
GRH and the project's primitive-character GRH. -/
theorem TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS_IFF_GRH :
    TextbookGeneralizedRiemannHypothesis ↔ GeneralizedRiemannHypothesis := by
  exact ⟨TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS_IMPLIES_GRH,
    GRH_IMPLIES_TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS⟩

end CayleyGRHStrong
