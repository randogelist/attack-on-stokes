import OddZetaConditional.OddZetaUniformStructuralClosure
import Frontdoor.IntegerWitness

/-!
# Canonical odd-zeta certificates as project integer witnesses

The positive integer residual uses the numerator and reduced denominator
of the advanced canonical Euler--Hankel root. Its rational adjacent cost
bounds that residual. Choosing one certificate at each quadratic budget
therefore supplies the existing Frontdoor.QuadraticWitness endpoint,
while arbitrary budgets supply Intermediate.SmallIntegerForms directly.

The canonical quadratic selection theorem retains both index sequences
and their exact AdjacentCheck certificates in its conclusion. No arbitrary
approximation family is substituted in the all-odd statements.

The actual all-odd structural construction supplies positivity and
half-contraction internally. The only research input is the explicit
CONJECTURE_ZETA_ODD argument; no axiom-input module is imported.

PREPARED_SOURCE: static source preparation only; no local Lean execution.
The project integer-witness interfaces were read at attack-on-stokes
commit 926f9d9a748fa7ed10087f834a2ff391873fc35b.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.ConjectureZetaOddIntegerForms

open UniformAdjacentAdmission UniformAdjacentSaturation

/-- The literal integer form supplied by a reduced rational approximation. -/
def integerResidual (alpha : ℝ) (q : ℚ) : ℝ :=
  ((q.den : ℤ) : ℝ) * alpha - (q.num : ℝ)

theorem integerResidual_eq_den_mul_error (alpha : ℝ) (q : ℚ) :
    integerResidual alpha q =
      (q.den : ℝ) * (alpha - (q : ℝ)) := by
  have hden : (q.den : ℝ) ≠ 0 := by
    have hp : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
    exact hp.ne'
  simp only [integerResidual, Int.cast_natCast]
  rw [Rat.cast_def]
  field_simp [hden] <;> ring

/-- The advanced root gives a positive integer form bounded by its exact
adjacent rational cost, with no denominator substitution. -/
theorem integerResidual_pos_le_cost
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (J n : ℕ) :
    0 < integerResidual alpha (r (J + 1) n) ∧
      integerResidual alpha (r (J + 1) n) ≤ (cost r J n : ℝ) := by
  have hb := adjacent_next_error_bounds alpha r hpos hhalf J n
  have hden : (0 : ℝ) < ((r (J + 1) n).den : ℝ) := by
    exact_mod_cast (r (J + 1) n).den_pos
  constructor
  · rw [integerResidual_eq_den_mul_error]
    exact mul_pos hden hb.1
  · calc
      integerResidual alpha (r (J + 1) n) =
          ((r (J + 1) n).den : ℝ) * rootError alpha r (J + 1) n :=
        integerResidual_eq_den_mul_error alpha (r (J + 1) n)
      _ ≤ ((r (J + 1) n).den : ℝ) * (adjacentGap r J n : ℝ) :=
        mul_le_mul_of_nonneg_left hb.2 hden.le
      _ = (cost r J n : ℝ) := by
        simp only [cost, Rat.cast_mul, Rat.cast_natCast]

/-- One finite adjacent check gives a strict reciprocal integer-form bound. -/
theorem integerResidual_lt_inverse_budget_of_adjacentCheck
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (B J n : ℕ) (hB : 1 ≤ B) (hc : AdjacentCheck r B J n) :
    0 < integerResidual alpha (r (J + 1) n) ∧
      integerResidual alpha (r (J + 1) n) < 1 / (B : ℝ) := by
  have hr := integerResidual_pos_le_cost alpha r hpos hhalf J n
  have hBR : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (show 0 < B by omega)
  have hcheckR : (B : ℝ) * (cost r J n : ℝ) < 1 := by
    simpa only [cost, Rat.cast_mul, Rat.cast_natCast, mul_assoc] using
      (adjacentCheck_iff_real r B J n).mp hc
  have hscaled :
      (B : ℝ) * integerResidual alpha (r (J + 1) n) < 1 :=
    (mul_le_mul_of_nonneg_left hr.2 hBR.le).trans_lt hcheckR
  refine ⟨hr.1, (lt_div_iff₀ hBR).mpr ?_⟩
  simpa only [mul_comm] using hscaled

/-- Direct adapter to the existing integer-form soundness interface. -/
theorem smallIntegerForms_of_adjacentAdmission
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (ha : AdjacentAdmission r) :
    IrrationalityOperator.Intermediate.SmallIntegerForms alpha := by
  intro epsilon hepsilon
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / epsilon)
  have hBR : (0 : ℝ) < (B : ℝ) := (one_div_pos.mpr hepsilon).trans hB
  have hBN : 1 ≤ B := by
    have hp : 0 < B := by exact_mod_cast hBR
    omega
  obtain ⟨J, n, hc⟩ := ha B hBN
  have hr := integerResidual_lt_inverse_budget_of_adjacentCheck
    alpha r hpos hhalf B J n hBN hc
  have hprod : (1 : ℝ) < (B : ℝ) * epsilon :=
    (div_lt_iff₀ hepsilon).mp hB
  have hsmall : 1 / (B : ℝ) < epsilon := by
    apply (div_lt_iff₀ hBR).mpr
    simpa only [mul_comm] using hprod
  exact ⟨(r (J + 1) n).num, ((r (J + 1) n).den : ℤ),
    hr.1, hr.2.trans hsmall⟩

/-- Quadratic sampling retains the selected root indices and the finite
rational check supporting each integer residual. -/
theorem quadratic_residuals_of_adjacentAdmission
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (ha : AdjacentAdmission r) :
    ∃ J n : ℕ → ℕ, ∀ t : ℕ,
      AdjacentCheck r ((t + 3) ^ 2) (J t) (n t) ∧
        0 < integerResidual alpha (r (J t + 1) (n t)) ∧
        integerResidual alpha (r (J t + 1) (n t)) ≤
          2 / ((t : ℝ) + 3) ^ 2 := by
  classical
  have hbudget (t : ℕ) : 1 ≤ (t + 3) ^ 2 := by
    have hp : 0 < (t + 3) ^ 2 := by positivity
    omega
  have hchoices : ∀ t : ℕ, ∃ J n : ℕ,
      AdjacentCheck r ((t + 3) ^ 2) J n :=
    fun t => ha ((t + 3) ^ 2) (hbudget t)
  choose J n hchecks using hchoices
  refine ⟨J, n, ?_⟩
  intro t
  have hr := integerResidual_lt_inverse_budget_of_adjacentCheck
    alpha r hpos hhalf ((t + 3) ^ 2) (J t) (n t)
    (hbudget t) (hchecks t)
  have hbound :
      integerResidual alpha (r (J t + 1) (n t)) <
        1 / ((t : ℝ) + 3) ^ 2 := by
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hr.2
  have henlarge : (1 : ℝ) / ((t : ℝ) + 3) ^ 2 ≤
      2 / ((t : ℝ) + 3) ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  exact ⟨hchecks t, hr.1, hbound.le.trans henlarge⟩

/-- The Frontdoor witness consists of advanced reduced root numerators
and denominators selected by the preceding theorem. -/
theorem quadraticWitness_of_adjacentAdmission
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (ha : AdjacentAdmission r) :
    NumberTheory.Frontdoor.QuadraticWitness alpha := by
  obtain ⟨J, n, hres⟩ :=
    quadratic_residuals_of_adjacentAdmission alpha r hpos hhalf ha
  exact ⟨fun t => (r (J t + 1) (n t)).num,
    fun t => ((r (J t + 1) (n t)).den : ℤ),
    fun t => (hres t).2⟩

/-- Canonical provenance is explicit in the all-odd quadratic selection. -/
theorem CANONICAL_QUADRATIC_RESIDUALS_OF_CONJECTURE_ZETA_ODD
    (h : CONJECTURE_ZETA_ODD) (k : ℕ) (hk : 1 ≤ k) :
    ∃ J n : ℕ → ℕ, ∀ t : ℕ,
      AdjacentCheck (OddZetaEulerHankel.hankelRoot k)
          ((t + 3) ^ 2) (J t) (n t) ∧
        0 < integerResidual (oddZeta k)
          (OddZetaEulerHankel.hankelRoot k (J t + 1) (n t)) ∧
        integerResidual (oddZeta k)
          (OddZetaEulerHankel.hankelRoot k (J t + 1) (n t)) ≤
            2 / ((t : ℝ) + 3) ^ 2 :=
  quadratic_residuals_of_adjacentAdmission
    (oddZeta k) (OddZetaEulerHankel.hankelRoot k)
    (OddZetaUniformStructuralClosure.ODD_ZETA_POSITIVE_ERRORS k hk)
    (OddZetaUniformStructuralClosure.ODD_ZETA_HALF_CONTRACTION k hk)
    (h k hk)

/-- Uniform actual project integer forms require only the frozen conjecture. -/
theorem SMALL_INTEGER_FORMS_OF_CONJECTURE_ZETA_ODD
    (h : CONJECTURE_ZETA_ODD) :
    ∀ k : ℕ, 1 ≤ k →
      IrrationalityOperator.Intermediate.SmallIntegerForms (oddZeta k) := by
  intro k hk
  exact smallIntegerForms_of_adjacentAdmission
    (oddZeta k) (OddZetaEulerHankel.hankelRoot k)
    (OddZetaUniformStructuralClosure.ODD_ZETA_POSITIVE_ERRORS k hk)
    (OddZetaUniformStructuralClosure.ODD_ZETA_HALF_CONTRACTION k hk)
    (h k hk)

/-- Uniform Frontdoor witnesses retain the canonical root construction. -/
theorem QUADRATIC_WITNESS_OF_CONJECTURE_ZETA_ODD
    (h : CONJECTURE_ZETA_ODD) :
    ∀ k : ℕ, 1 ≤ k → NumberTheory.Frontdoor.QuadraticWitness (oddZeta k) := by
  intro k hk
  exact quadraticWitness_of_adjacentAdmission
    (oddZeta k) (OddZetaEulerHankel.hankelRoot k)
    (OddZetaUniformStructuralClosure.ODD_ZETA_POSITIVE_ERRORS k hk)
    (OddZetaUniformStructuralClosure.ODD_ZETA_HALF_CONTRACTION k hk)
    (h k hk)

/-- The existing independent E01 theorem consumes the constructed integer forms. -/
theorem ALL_ODD_ZETA_IRRATIONAL_VIA_INTEGER_FORMS
    (h : CONJECTURE_ZETA_ODD) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) := by
  intro k hk
  exact IrrationalityOperator.Intermediate.E01_integer_form_soundness
    (oddZeta k) (SMALL_INTEGER_FORMS_OF_CONJECTURE_ZETA_ODD h k hk)

/-- The existing Frontdoor receiver consumes the constructed quadratic witnesses. -/
theorem ALL_ODD_ZETA_IRRATIONAL_VIA_FRONTDOOR
    (h : CONJECTURE_ZETA_ODD) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) := by
  intro k hk
  exact NumberTheory.Frontdoor.irrational_of_quadraticWitness
    (QUADRATIC_WITNESS_OF_CONJECTURE_ZETA_ODD h k hk)

end AttackOnZeta.ConjectureZetaOddIntegerForms
