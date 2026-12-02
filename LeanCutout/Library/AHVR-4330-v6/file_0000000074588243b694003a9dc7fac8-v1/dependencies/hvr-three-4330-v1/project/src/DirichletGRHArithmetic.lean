import DirichletPrimitiveZeros

/-! Equivalence of the primitive, completed, and all-character formulations of GRH. -/

namespace CayleyGRHStrong

open CayleyGRHClosure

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
  simp only [CompletedDirichletRiemannHypothesis, DirichletRiemannHypothesis,
    DIRICHLET_NONTRIVIAL_ZERO_IFF_COMPLETED_DIRICHLET_NONTRIVIAL_ZERO]

/-- GRH stated directly for the actual completed primitive Dirichlet L-functions. -/
def CompletedGeneralizedRiemannHypothesis : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → CompletedDirichletRiemannHypothesis χ

/-- The completed-L formulation is exactly the existing Dirichlet GRH. -/
theorem COMPLETED_GRH_IFF_GRH :
    CompletedGeneralizedRiemannHypothesis ↔ GeneralizedRiemannHypothesis := by
  simp only [CompletedGeneralizedRiemannHypothesis, GeneralizedRiemannHypothesis,
    COMPLETED_DIRICHLET_RH_IFF_DIRICHLET_RH]

/-- A complex Dirichlet-character value has norm at most one.  If it is
nonzero then it comes from the finite unit group `(ZMod N)ˣ`, hence has finite
multiplicative order and therefore norm exactly one. -/
theorem DIRICHLET_CHARACTER_NORM_APPLY_LE_ONE
    {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖χ n‖ ≤ 1 := χ.norm_le_one n

/-- The finite Euler factors introduced by changing the level of a Dirichlet
character cannot vanish in the open right half-plane.  Their possible zeros
all lie on `Re(s)=0`. -/
theorem DIRICHLET_CHANGE_LEVEL_EULER_FACTOR_NE_ZERO_OF_RE_POS
    {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have hpw : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simpa using hs)
  apply sub_ne_zero.mpr
  intro heq
  have hn := mul_lt_one_of_nonneg_of_lt_one_right (χ.norm_le_one p) (norm_nonneg _) hpw
  rw [← norm_mul, ← heq, norm_one] at hn
  exact lt_irrefl _ hn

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
  have hs_ne_one : s ≠ 1 := by rintro rfl; norm_num at hs1
  have hchange := DirichletCharacter.LFunction_changeLevel
    χ.conductor_dvd_level χ.primitiveCharacter (s := s) (Or.inr hs_ne_one)
  rw [χ.changeLevel_primitiveCharacter, hz] at hchange
  exact (mul_eq_zero.mp hchange.symm).resolve_right
    (DIRICHLET_CHANGE_LEVEL_EULER_PRODUCT_NE_ZERO_OF_RE_POS (N := N) χ.primitiveCharacter hs0)

/-- The primitive-character GRH already formalized in the project implies the
literal textbook statement for every Dirichlet character. -/
theorem GRH_IMPLIES_TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS :
    GeneralizedRiemannHypothesis → TextbookGeneralizedRiemannHypothesis := by
  intro hGRH N _ χ s hs
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact hGRH χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s
    ⟨LFUNCTION_ZERO_IMPLIES_PRIMITIVE_LFUNCTION_ZERO_IN_CRITICAL_STRIP χ hs.2.1 hs.2.2 hs.1, hs.2⟩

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
