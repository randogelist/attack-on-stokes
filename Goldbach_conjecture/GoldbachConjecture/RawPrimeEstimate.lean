import Mathlib

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace GoldbachConjecture.RawPrimeEstimate

/-!
Concrete predicate copied from the historical AHVRPNT arithmetic/Mellin/boundary
definitions at 03d04eadf1a3f54943ee2020a54492f552deaab7. The historical theorem
requires ArithmeticHilbertVectorResolvent. There is deliberately no new axiom
for a premise-free inhabitant of the all-primitive condition.
-/

def twistCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

def principalIndicator (q : ℕ) : ℂ := if q = 1 then 1 else 0

def psiSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, twistCoeff χ n

def psiError {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  psiSum χ t - principalIndicator q * (t : ℂ)

def RawCharacterEstimate {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t ∈ Set.Ioi (1 : ℝ),
    ‖psiError χ t‖ ≤ C * (L + Real.log t)^2 * t^(1/2 : ℝ)

def AllPrimitiveRawCharacterEstimate : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → RawCharacterEstimate χ

end GoldbachConjecture.RawPrimeEstimate
