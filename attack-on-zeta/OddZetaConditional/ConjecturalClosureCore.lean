import OddZetaConditional.ConjectureZetaOddGPAttachment
import OddZetaConditional.ConjectureZetaOddConsequences
import OddZetaConditional.ConjectureZetaOddCertificates
import OddZetaConditional.FactorialSeparation

/-!
# A named conjectural closure chain for the actual all-odd goal

The goal is irrationality of every actual odd zeta value, and
CONJECTURE_ZETA_ODD keeps its fixed canonical Euler--Hankel definition.
The OPEN reverse-completeness hypothesis below asks an irrationality or
factorial-separation witness to lift into that particular rational family.
It is a hypothesis, not a theorem asserting that the lifting is known.

The factorial characterization and the score/GP/cofinal-slope adapters
are existing implications or equivalences. Only the stated reverse
completeness premise closes the arrow from the goal to canonical admission.
This module introduces no axioms and imports no CZO axiom-input module.

PREPARED_SOURCE: source preparation and static inspection only; native
elaboration evidence must be supplied separately for the exact revision.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.ConjecturalClosureCore

open UniformAdjacentAdmission UniformAdjacentSaturation
open UniformAdjacentQQRHAttachment

/-- The project goal concerns the actual values, with every intended weight. -/
def AllOddZetaIrrational : Prop :=
  ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k)

/-- The existing factorial endpoint, uniformly at the actual odd values. -/
def UniformFactorialSeparation : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    FactorialSeparation.CofinalFactorialSeparation (oddZeta k)

def UniformCanonicalScoreSaturation : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ScoreSaturation (OddZetaEulerHankel.hankelRoot k)

def UniformCanonicalCofinalSlopes : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    CofinalArithmeticSlopes (OddZetaEulerHankel.hankelRoot k)

/-- OPEN bridge: irrationality must produce admission in the fixed
canonical family, not in an existentially chosen rational approximation. -/
def IrrationalityToCanonicalAdmission : Prop :=
  ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) →
    AdjacentAdmission (OddZetaEulerHankel.hankelRoot k)

/-- The same OPEN bridge stated at the actual factorial endpoint. -/
def FactorialToCanonicalAdmission : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    FactorialSeparation.CofinalFactorialSeparation (oddZeta k) →
      AdjacentAdmission (OddZetaEulerHankel.hankelRoot k)

theorem canonicalAdmission_implies_irrational
    (k : ℕ) (hk : 1 ≤ k)
    (h : AdjacentAdmission (OddZetaEulerHankel.hankelRoot k)) :
    Irrational (oddZeta k) :=
  irrational_of_adjacent_admission (oddZeta k)
    (OddZetaEulerHankel.hankelRoot k)
    (OddZetaUniformStructuralClosure.ODD_ZETA_POSITIVE_ERRORS k hk)
    (OddZetaUniformStructuralClosure.ODD_ZETA_HALF_CONTRACTION k hk) h

/-- This identifies two formulations of the missing bridge; it does not
provide an inhabitant of either formulation. -/
theorem IRRATIONALITY_TO_CANONICAL_ADMISSION_IFF_FACTORIAL_TO_CANONICAL_ADMISSION :
    IrrationalityToCanonicalAdmission ↔ FactorialToCanonicalAdmission := by
  constructor
  · intro h k hk hf
    exact h k hk
      ((FactorialSeparation.irrational_iff_cofinalFactorialSeparation
        (oddZeta k)).mpr hf)
  · intro h k hk hi
    exact h k hk
      ((FactorialSeparation.irrational_iff_cofinalFactorialSeparation
        (oddZeta k)).mp hi)

theorem irrational_iff_canonicalAdmission
    (hcomplete : IrrationalityToCanonicalAdmission)
    (k : ℕ) (hk : 1 ≤ k) :
    Irrational (oddZeta k) ↔
      AdjacentAdmission (OddZetaEulerHankel.hankelRoot k) :=
  ⟨hcomplete k hk, canonicalAdmission_implies_irrational k hk⟩

/-- Explicit finite-output form of the OPEN lifting requirement. -/
theorem canonical_check_of_irrationality
    (hcomplete : IrrationalityToCanonicalAdmission)
    (k : ℕ) (hk : 1 ≤ k) (hi : Irrational (oddZeta k))
    (B : ℕ) (hB : 1 ≤ B) :
    ∃ J n : ℕ, AdjacentCheck (OddZetaEulerHankel.hankelRoot k) B J n :=
  hcomplete k hk hi B hB

theorem ALL_ODD_ZETA_IRRATIONAL_IFF_UNIFORM_FACTORIAL_SEPARATION :
    AllOddZetaIrrational ↔ UniformFactorialSeparation := by
  constructor
  · intro h k hk
    exact (FactorialSeparation.irrational_iff_cofinalFactorialSeparation
      (oddZeta k)).mp (h k hk)
  · intro h k hk
    exact (FactorialSeparation.irrational_iff_cofinalFactorialSeparation
      (oddZeta k)).mpr (h k hk)

/-- The only reverse-conjectural arrow in the arithmetic core. -/
theorem ALL_ODD_ZETA_IRRATIONAL_IFF_CONJECTURE_ZETA_ODD
    (hcomplete : IrrationalityToCanonicalAdmission) :
    AllOddZetaIrrational ↔ CONJECTURE_ZETA_ODD := by
  constructor
  · intro h k hk
    exact hcomplete k hk (h k hk)
  · intro h
    exact CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL h

theorem UNIFORM_FACTORIAL_SEPARATION_IFF_CONJECTURE_ZETA_ODD
    (hcomplete : IrrationalityToCanonicalAdmission) :
    UniformFactorialSeparation ↔ CONJECTURE_ZETA_ODD :=
  ALL_ODD_ZETA_IRRATIONAL_IFF_UNIFORM_FACTORIAL_SEPARATION.symm.trans
    (ALL_ODD_ZETA_IRRATIONAL_IFF_CONJECTURE_ZETA_ODD hcomplete)

theorem UNIFORM_FACTORIAL_SEPARATION_IFF_CONJECTURE_ZETA_ODD_OF_FACTORIAL_LIFTING
    (hlift : FactorialToCanonicalAdmission) :
    UniformFactorialSeparation ↔ CONJECTURE_ZETA_ODD :=
  UNIFORM_FACTORIAL_SEPARATION_IFF_CONJECTURE_ZETA_ODD
    (IRRATIONALITY_TO_CANONICAL_ADMISSION_IFF_FACTORIAL_TO_CANONICAL_ADMISSION.mpr hlift)

/-- This unconditional identity makes the missing content visible:
the goal alone is not silently substituted for canonical completeness. -/
theorem CONJECTURE_ZETA_ODD_IFF_GOAL_AND_CANONICAL_COMPLETENESS :
    CONJECTURE_ZETA_ODD ↔
      AllOddZetaIrrational ∧ IrrationalityToCanonicalAdmission := by
  constructor
  · intro h
    exact ⟨CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL h,
      fun k hk _ => h k hk⟩
  · rintro ⟨hgoal, hcomplete⟩ k hk
    exact hcomplete k hk (hgoal k hk)

private theorem canonical_cost_pos (k : ℕ) (hk : 1 ≤ k) (J n : ℕ) :
    0 < cost (OddZetaEulerHankel.hankelRoot k) J n :=
  ConjectureZetaOdd.StructuralProviders.cost_pos
    OddZetaUniformStructuralClosure.canonicalStructuralProviders k hk J n

theorem CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_SCORE_SATURATION :
    CONJECTURE_ZETA_ODD ↔ UniformCanonicalScoreSaturation :=
  ConjectureZetaOddConsequences.CONJECTURE_ZETA_ODD_IFF_UNIFORM_SCORE_SATURATION
    (fun k hk J n => (canonical_cost_pos k hk J n).le)

theorem CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_GP_ADMISSION :
    CONJECTURE_ZETA_ODD ↔
      ConjectureZetaOddGPAttachment.UniformCanonicalGPAdmission :=
  ConjectureZetaOddGPAttachment.CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_GP_ADMISSION

theorem CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_COFINAL_SLOPES :
    CONJECTURE_ZETA_ODD ↔ UniformCanonicalCofinalSlopes :=
  ConjectureZetaOddConsequences.CONJECTURE_ZETA_ODD_IFF_UNIFORM_COFINAL_ARITHMETIC_SLOPES
    canonical_cost_pos

theorem UNIFORM_CANONICAL_SCORE_IFF_GP_ADMISSION :
    UniformCanonicalScoreSaturation ↔
      ConjectureZetaOddGPAttachment.UniformCanonicalGPAdmission :=
  CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_SCORE_SATURATION.symm.trans
    CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_GP_ADMISSION

theorem UNIFORM_CANONICAL_GP_ADMISSION_IFF_COFINAL_SLOPES :
    ConjectureZetaOddGPAttachment.UniformCanonicalGPAdmission ↔
      UniformCanonicalCofinalSlopes :=
  CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_GP_ADMISSION.symm.trans
    CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_COFINAL_SLOPES

theorem ALL_ODD_ZETA_IRRATIONAL_IFF_UNIFORM_CANONICAL_GP_ADMISSION
    (hcomplete : IrrationalityToCanonicalAdmission) :
    AllOddZetaIrrational ↔
      ConjectureZetaOddGPAttachment.UniformCanonicalGPAdmission :=
  (ALL_ODD_ZETA_IRRATIONAL_IFF_CONJECTURE_ZETA_ODD hcomplete).trans
    CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_GP_ADMISSION

theorem ALL_ODD_ZETA_IRRATIONAL_IFF_UNIFORM_CANONICAL_COFINAL_SLOPES
    (hcomplete : IrrationalityToCanonicalAdmission) :
    AllOddZetaIrrational ↔ UniformCanonicalCofinalSlopes :=
  (ALL_ODD_ZETA_IRRATIONAL_IFF_CONJECTURE_ZETA_ODD hcomplete).trans
    CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_COFINAL_SLOPES

/-- The finite diagonal checks retain the same canonical roots and budgets. -/
theorem ALL_ODD_ZETA_IRRATIONAL_IFF_DIAGONAL_CERTIFICATES
    (hcomplete : IrrationalityToCanonicalAdmission) :
    AllOddZetaIrrational ↔ ConjectureZetaOddCertificates.DiagonalCertificates :=
  (ALL_ODD_ZETA_IRRATIONAL_IFF_CONJECTURE_ZETA_ODD hcomplete).trans
    ConjectureZetaOddCertificates.CONJECTURE_ZETA_ODD_IFF_DIAGONAL_CERTIFICATES

/-- The successive named edges, with the OPEN premise displayed once.
The first and last three equivalences are unconditional source results;
the factorial-to-canonical edge is the added completeness conjecture. -/
theorem CONJECTURAL_GOAL_CHAIN
    (hcomplete : IrrationalityToCanonicalAdmission) :
    (AllOddZetaIrrational ↔ UniformFactorialSeparation) ∧
    (UniformFactorialSeparation ↔ CONJECTURE_ZETA_ODD) ∧
    (CONJECTURE_ZETA_ODD ↔ UniformCanonicalScoreSaturation) ∧
    (UniformCanonicalScoreSaturation ↔
      ConjectureZetaOddGPAttachment.UniformCanonicalGPAdmission) ∧
    (ConjectureZetaOddGPAttachment.UniformCanonicalGPAdmission ↔
      UniformCanonicalCofinalSlopes) :=
  ⟨ALL_ODD_ZETA_IRRATIONAL_IFF_UNIFORM_FACTORIAL_SEPARATION,
    UNIFORM_FACTORIAL_SEPARATION_IFF_CONJECTURE_ZETA_ODD hcomplete,
    CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_SCORE_SATURATION,
    UNIFORM_CANONICAL_SCORE_IFF_GP_ADMISSION,
    UNIFORM_CANONICAL_GP_ADMISSION_IFF_COFINAL_SLOPES⟩

end AttackOnZeta.ConjecturalClosureCore
