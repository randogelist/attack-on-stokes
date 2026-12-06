import OddZetaConditional.ConjectureZetaOdd
import OddZetaConditional.Zeta7QQRHAttachment

/-!
# Consequences of the literal uniform odd-zeta admission conjecture

PREPARED_SOURCE: static inspection only; no Lean execution or certification
is claimed. CONJECTURE_ZETA_ODD names the literal all-odd Euler--Hankel
adjacent admission. It is an ordinary hypothesis, not an asserted axiom.

The integer cross-numerator reformulation needs no structural provider.
The score and slope reformulations retain their explicit cost hypotheses.
All-odd irrationality retains the actual positive-error and half-contraction
providers. The seventh-zeta specialization instead reuses its existing
concrete providers through the equality of the literal root families.

Native QQRH sampling remains an additional hypothesis. Uniform certified
admission is exactly the conjecture together with all-slope QQRH. Optional
transport to literal RH takes an equivalence proof, not an inhabitant of
the stronger QQRHIdentification endpoint. No research axiom or omitted proof
is introduced.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.ConjectureZetaOddConsequences

open UniformAdjacentAdmission UniformAdjacentSaturation
open UniformAdjacentQQRHAttachment

/-- Positive costs follow from the two explicitly supplied analytic facts. -/
theorem cost_pos_of_structuralProviders
    (hstruct : ConjectureZetaOdd.StructuralProviders)
    (k : ℕ) (hk : 1 ≤ k) (J n : ℕ) :
    0 < cost (OddZetaEulerHankel.hankelRoot k) J n :=
  ConjectureZetaOdd.StructuralProviders.cost_pos hstruct k hk J n

/-- The anchor is exactly the uniform integer cross-numerator admission. -/
theorem CONJECTURE_ZETA_ODD_IFF_UNIFORM_CROSS_ADMISSION :
    CONJECTURE_ZETA_ODD ↔
      ∀ k : ℕ, 1 ≤ k → CrossAdmission (OddZetaEulerHankel.hankelRoot k) := by
  constructor
  · intro h k hk
    exact (ADJACENT_ADMISSION_IFF_CROSS_ADMISSION
      (OddZetaEulerHankel.hankelRoot k)).mp (h k hk)
  · intro h k hk
    exact (ADJACENT_ADMISSION_IFF_CROSS_ADMISSION
      (OddZetaEulerHankel.hankelRoot k)).mpr (h k hk)

/-- Nonnegative costs are the precise hypothesis used by the score adapter. -/
theorem CONJECTURE_ZETA_ODD_IFF_UNIFORM_SCORE_SATURATION
    (hcost : ∀ k : ℕ, 1 ≤ k → ∀ J n : ℕ,
      0 ≤ cost (OddZetaEulerHankel.hankelRoot k) J n) :
    CONJECTURE_ZETA_ODD ↔
      ∀ k : ℕ, 1 ≤ k → ScoreSaturation (OddZetaEulerHankel.hankelRoot k) := by
  constructor
  · intro h k hk
    exact (ADJACENT_ADMISSION_IFF_SCORE_SATURATION
      (OddZetaEulerHankel.hankelRoot k) (hcost k hk)).mp (h k hk)
  · intro h k hk
    exact (ADJACENT_ADMISSION_IFF_SCORE_SATURATION
      (OddZetaEulerHankel.hankelRoot k) (hcost k hk)).mpr (h k hk)

/-- Strictly positive costs identify admission with cofinal real slopes. -/
theorem CONJECTURE_ZETA_ODD_IFF_UNIFORM_COFINAL_ARITHMETIC_SLOPES
    (hcost : ∀ k : ℕ, 1 ≤ k → ∀ J n : ℕ,
      0 < cost (OddZetaEulerHankel.hankelRoot k) J n) :
    CONJECTURE_ZETA_ODD ↔
      ∀ k : ℕ, 1 ≤ k →
        CofinalArithmeticSlopes (OddZetaEulerHankel.hankelRoot k) := by
  constructor
  · intro h k hk
    exact (ADJACENT_ADMISSION_IFF_COFINAL_ARITHMETIC_SLOPES
      (OddZetaEulerHankel.hankelRoot k) (hcost k hk)).mp (h k hk)
  · intro h k hk
    exact (ADJACENT_ADMISSION_IFF_COFINAL_ARITHMETIC_SLOPES
      (OddZetaEulerHankel.hankelRoot k) (hcost k hk)).mpr (h k hk)

/-- The all-odd conclusion retains its all-odd analytic providers. -/
theorem ALL_ODD_ZETA_IRRATIONAL_OF_CONJECTURE_ZETA_ODD
    (hstruct : ConjectureZetaOdd.StructuralProviders)
    (h : CONJECTURE_ZETA_ODD) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ALL_ODD_ZETA_IRRATIONAL_OF_UNIFORM_ADJACENT_ADMISSION
    OddZetaEulerHankel.hankelRoot
    hstruct.positiveErrors hstruct.halfContraction h

/-- The anchor contains admission for the existing actual seventh-zeta roots. -/
theorem zeta7_adjacentAdmission_of_conjecture
    (h : CONJECTURE_ZETA_ODD) :
    AdjacentAdmission Zeta7EulerHankel.hankelRoot := by
  have h7 : AdjacentAdmission (OddZetaEulerHankel.hankelRoot 3) :=
    h 3 (by omega)
  rw [OddZetaEulerHankel.hankelRoot_three] at h7
  exact h7

/-- The seventh-zeta structural providers are already attached to this family. -/
theorem ZETA7_IRRATIONAL_OF_CONJECTURE_ZETA_ODD
    (h : CONJECTURE_ZETA_ODD) : Irrational (oddZeta 3) :=
  irrational_of_adjacent_admission (oddZeta 3) Zeta7EulerHankel.hankelRoot
    Zeta7UniformGramAttachment.ZETA7_POSITIVE_ERRORS
    Zeta7UniformGramAttachment.ZETA7_HALF_CONTRACTION
    (zeta7_adjacentAdmission_of_conjecture h)

/-- A single actual benchmark supplies a cofinal native QQRH sampling grid. -/
theorem ZETA7_SAMPLING_IFF_ALL_SLOPE_QQRH_OF_CONJECTURE_ZETA_ODD
    (h : CONJECTURE_ZETA_ODD) :
    NativeQQRHOnArithmeticSlopes Zeta7EulerHankel.hankelRoot ↔
      LanglandsAssembly.AllSlopeQQRH :=
  NATIVE_QQRH_ON_ARITHMETIC_SLOPES_IFF_ALL_SLOPE_QQRH
    Zeta7EulerHankel.hankelRoot
    Zeta7QQRHAttachment.ZETA7_ARITHMETIC_COST_POS
    (zeta7_adjacentAdmission_of_conjecture h)

theorem ALL_SLOPE_QQRH_OF_CONJECTURE_ZETA_ODD_AND_ZETA7_SAMPLING
    (h : CONJECTURE_ZETA_ODD)
    (hq : NativeQQRHOnArithmeticSlopes Zeta7EulerHankel.hankelRoot) :
    LanglandsAssembly.AllSlopeQQRH :=
  (ZETA7_SAMPLING_IFF_ALL_SLOPE_QQRH_OF_CONJECTURE_ZETA_ODD h).mp hq

/-- These two conclusions retain their respective arithmetic and native inputs. -/
theorem ALL_ODD_ZETA_IRRATIONAL_AND_ALL_SLOPE_QQRH_OF_CONJECTURE_AND_SAMPLING
    (hstruct : ConjectureZetaOdd.StructuralProviders)
    (h : CONJECTURE_ZETA_ODD)
    (hq : NativeQQRHOnArithmeticSlopes Zeta7EulerHankel.hankelRoot) :
    (∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k)) ∧ LanglandsAssembly.AllSlopeQQRH :=
  ⟨ALL_ODD_ZETA_IRRATIONAL_OF_CONJECTURE_ZETA_ODD hstruct h,
    ALL_SLOPE_QQRH_OF_CONJECTURE_ZETA_ODD_AND_ZETA7_SAMPLING h hq⟩

/-- Uniform native-certified admission is the conjunction, not either factor. -/
theorem UNIFORM_QQRH_CERTIFIED_ADMISSION_IFF_CONJECTURE_AND_ALL_SLOPE_QQRH
    (hcost : ∀ k : ℕ, 1 ≤ k → ∀ J n : ℕ,
      0 < cost (OddZetaEulerHankel.hankelRoot k) J n) :
    (∀ k : ℕ, 1 ≤ k →
      QQRHCertifiedAdmission (OddZetaEulerHankel.hankelRoot k)) ↔
      CONJECTURE_ZETA_ODD ∧ LanglandsAssembly.AllSlopeQQRH := by
  constructor
  · intro hcert
    refine ⟨?_, ?_⟩
    · intro k hk
      exact adjacentAdmission_of_qqrhCertifiedAdmission
        (OddZetaEulerHankel.hankelRoot k) (hcert k hk)
    · exact allSlopeQQRH_of_qqrhCertifiedAdmission
        (OddZetaEulerHankel.hankelRoot 3) (hcost 3 (by omega))
        (hcert 3 (by omega))
  · rintro ⟨h, hq⟩ k hk
    exact (QQRH_CERTIFIED_ADMISSION_IFF_ADMISSION_AND_ALL_SLOPE_QQRH
      (OddZetaEulerHankel.hankelRoot k) (hcost k hk)).mpr ⟨h k hk, hq⟩

/-- The structural package supplies the positive-cost premise explicitly. -/
theorem UNIFORM_QQRH_CERTIFIED_ADMISSION_IFF_OF_STRUCTURAL_PROVIDERS
    (hstruct : ConjectureZetaOdd.StructuralProviders) :
    (∀ k : ℕ, 1 ≤ k →
      QQRHCertifiedAdmission (OddZetaEulerHankel.hankelRoot k)) ↔
      CONJECTURE_ZETA_ODD ∧ LanglandsAssembly.AllSlopeQQRH :=
  UNIFORM_QQRH_CERTIFIED_ADMISSION_IFF_CONJECTURE_AND_ALL_SLOPE_QQRH
    (fun k hk J n => cost_pos_of_structuralProviders hstruct k hk J n)

/-- Literal RH transport requires only a supplied equivalence proof. -/
theorem UNIFORM_QQRH_CERTIFIED_ADMISSION_IFF_CONJECTURE_AND_RH
    (hcost : ∀ k : ℕ, 1 ≤ k → ∀ J n : ℕ,
      0 < cost (OddZetaEulerHankel.hankelRoot k) J n)
    (hident : _root_.RiemannHypothesis ↔ LanglandsAssembly.AllSlopeQQRH) :
    (∀ k : ℕ, 1 ≤ k →
      QQRHCertifiedAdmission (OddZetaEulerHankel.hankelRoot k)) ↔
      CONJECTURE_ZETA_ODD ∧ _root_.RiemannHypothesis := by
  rw [UNIFORM_QQRH_CERTIFIED_ADMISSION_IFF_CONJECTURE_AND_ALL_SLOPE_QQRH hcost]
  constructor
  · rintro ⟨h, hq⟩
    exact ⟨h, hident.mpr hq⟩
  · rintro ⟨h, hRH⟩
    exact ⟨h, hident.mp hRH⟩

end AttackOnZeta.ConjectureZetaOddConsequences
