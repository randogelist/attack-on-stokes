import OddZetaConditional.CanonicalHeightSandwichClosure
import OddZetaConditional.ConjectureZetaOddGPAttachment
import OddZetaConditional.ConjectureZetaOddIntegerForms
import OddZetaConditional.ConjectureZetaOddProjectAttachments

/-!
# Project atlas for the exact canonical height frontier

Every theorem here transports the unchanged finite height sandwich through an
already defined project endpoint.  No reverse implication from generic
irrationality, GGH, or QQRH to the canonical height producer is asserted.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.CanonicalHeightProjectAtlas

open CanonicalHeightSandwichClosure
open ConjectureZetaOddGPAttachment
open UniformAdjacentSaturation
open UniformAdjacentQQRHAttachment

/-- The height frontier is exactly canonical GP score saturation. -/
theorem UNIFORM_HEIGHT_SANDWICH_IFF_UNIFORM_CANONICAL_GP_ADMISSION :
    UniformHeightSandwich ↔ UniformCanonicalGPAdmission := by
  calc
    UniformHeightSandwich ↔ CONJECTURE_ZETA_ODD :=
      CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.symm
    _ ↔ UniformCanonicalGPAdmission :=
      CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_GP_ADMISSION

/-- The same frontier is the existing uniform score-saturation endpoint. -/
theorem UNIFORM_HEIGHT_SANDWICH_IFF_UNIFORM_SCORE_SATURATION :
    UniformHeightSandwich ↔
      ∀ k : ℕ, 1 ≤ k →
        ScoreSaturation (OddZetaEulerHankel.hankelRoot k) := by
  calc
    UniformHeightSandwich ↔ CONJECTURE_ZETA_ODD :=
      CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.symm
    _ ↔ ∀ k : ℕ, 1 ≤ k →
        ScoreSaturation (OddZetaEulerHankel.hankelRoot k) :=
      ConjectureZetaOddProjectAttachments.CONJECTURE_ZETA_ODD_IFF_UNIFORM_SCORE_SATURATION

/-- The same frontier is cofinality of the canonical arithmetic QQRH slopes. -/
theorem UNIFORM_HEIGHT_SANDWICH_IFF_UNIFORM_COFINAL_ARITHMETIC_SLOPES :
    UniformHeightSandwich ↔
      ∀ k : ℕ, 1 ≤ k →
        CofinalArithmeticSlopes (OddZetaEulerHankel.hankelRoot k) := by
  calc
    UniformHeightSandwich ↔ CONJECTURE_ZETA_ODD :=
      CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.symm
    _ ↔ ∀ k : ℕ, 1 ≤ k →
        CofinalArithmeticSlopes (OddZetaEulerHankel.hankelRoot k) :=
      ConjectureZetaOddProjectAttachments.CONJECTURE_ZETA_ODD_IFF_UNIFORM_COFINAL_ARITHMETIC_SLOPES

/-- Direct transport into the project's generic small-integer-form interface. -/
theorem SMALL_INTEGER_FORMS_OF_UNIFORM_HEIGHT_SANDWICH
    (h : UniformHeightSandwich) :
    ∀ k : ℕ, 1 ≤ k →
      IrrationalityOperator.Intermediate.SmallIntegerForms (oddZeta k) :=
  ConjectureZetaOddIntegerForms.SMALL_INTEGER_FORMS_OF_CONJECTURE_ZETA_ODD
    (CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.mpr h)

/-- Direct transport into the project's Frontdoor quadratic witnesses. -/
theorem QUADRATIC_WITNESS_OF_UNIFORM_HEIGHT_SANDWICH
    (h : UniformHeightSandwich) :
    ∀ k : ℕ, 1 ≤ k → NumberTheory.Frontdoor.QuadraticWitness (oddZeta k) :=
  ConjectureZetaOddIntegerForms.QUADRATIC_WITNESS_OF_CONJECTURE_ZETA_ODD
    (CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.mpr h)

/-- The exact QQRH attachment remains a conjunction: arithmetic height
admission and native all-slope zero exclusion are independent components. -/
theorem UNIFORM_QQRH_CERTIFIED_ADMISSION_IFF_HEIGHT_AND_ALL_SLOPE_QQRH :
    (∀ k : ℕ, 1 ≤ k →
      QQRHCertifiedAdmission (OddZetaEulerHankel.hankelRoot k)) ↔
      UniformHeightSandwich ∧ LanglandsAssembly.AllSlopeQQRH := by
  constructor
  · intro h
    have hc :=
      ConjectureZetaOddProjectAttachments.UNIFORM_QQRH_CERTIFIED_ADMISSION_IFF_CONJECTURE_AND_ALL_SLOPE_QQRH.mp h
    exact ⟨CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.mp hc.1, hc.2⟩
  · rintro ⟨hHeight, hQQRH⟩
    exact
      ConjectureZetaOddProjectAttachments.UNIFORM_QQRH_CERTIFIED_ADMISSION_IFF_CONJECTURE_AND_ALL_SLOPE_QQRH.mpr
        ⟨CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.mpr hHeight, hQQRH⟩

/-- The height frontier reaches the project's uniform factorial-separation
endpoint through the actual odd-zeta irrationality receiver. -/
theorem UNIFORM_FACTORIAL_SEPARATION_OF_HEIGHT_SANDWICH
    (h : UniformHeightSandwich) :
    ∀ k : ℕ, 1 ≤ k →
      FactorialSeparation.CofinalFactorialSeparation (oddZeta k) :=
  ConjectureZetaOddProjectAttachments.CONJECTURE_ZETA_ODD_IMPLIES_UNIFORM_FACTORIAL_SEPARATION
    (CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.mpr h)

/-- Seventh-zeta carry certificate as one concrete project specialization. -/
theorem ZETA7_CARRY_OF_HEIGHT_SANDWICH
    (h : UniformHeightSandwich) :
    Zeta7CarryWitness.CofinalCarryCertificate :=
  ConjectureZetaOddProjectAttachments.CONJECTURE_ZETA_ODD_IMPLIES_ZETA7_CARRY
    (CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.mpr h)

end AttackOnZeta.CanonicalHeightProjectAtlas
