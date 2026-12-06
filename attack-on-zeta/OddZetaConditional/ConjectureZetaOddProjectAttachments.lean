import OddZetaConditional.OddZetaUniformStructuralClosure
import OddZetaConditional.ConjectureZetaOddConsequences
import OddZetaConditional.UniformAdjacentPrimitiveArithmetic
import OddZetaConditional.FactorialSeparation
import OddZetaConditional.Zeta7CarryEquivalence
import OddZetaConditional.Zeta7DiagonalEquivalence
import OddZetaConditional.Zeta7ResidueEquivalence

/-!
# Project endpoint attachments for the frozen odd-zeta conjecture

The uniform analytic construction supplies all structural fields internally.
The frozen arithmetic conjecture implies the project's all-weight factorial
separation endpoint and, at weight three, the actual Euler carry, window,
diagonal, and supplied-phase residue endpoints.

The reverse implication from factorial/carry separation to this particular
Hankel admission is not asserted. Native QQRH is an independent hypothesis;
its certified uniform attachment is exactly a conjunction. No axiom-input
module is imported and no new research axiom or omitted proof is introduced.

PREPARED_SOURCE: static source assembly; no native pass is claimed here.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.ConjectureZetaOddProjectAttachments

open UniformAdjacentAdmission UniformAdjacentSaturation
open UniformAdjacentQQRHAttachment

theorem canonical_cost_pos (k : ℕ) (hk : 1 ≤ k) (J n : ℕ) :
    0 < cost (OddZetaEulerHankel.hankelRoot k) J n :=
  ConjectureZetaOdd.StructuralProviders.cost_pos
    OddZetaUniformStructuralClosure.canonicalStructuralProviders k hk J n

/-- The score equivalence now has no external structural argument. -/
theorem CONJECTURE_ZETA_ODD_IFF_UNIFORM_SCORE_SATURATION :
    CONJECTURE_ZETA_ODD ↔
      ∀ k : ℕ, 1 ≤ k → ScoreSaturation (OddZetaEulerHankel.hankelRoot k) :=
  ConjectureZetaOddConsequences.CONJECTURE_ZETA_ODD_IFF_UNIFORM_SCORE_SATURATION
    (fun k hk J n => (canonical_cost_pos k hk J n).le)

theorem CONJECTURE_ZETA_ODD_IFF_UNIFORM_COFINAL_ARITHMETIC_SLOPES :
    CONJECTURE_ZETA_ODD ↔
      ∀ k : ℕ, 1 ≤ k → CofinalArithmeticSlopes (OddZetaEulerHankel.hankelRoot k) :=
  ConjectureZetaOddConsequences.CONJECTURE_ZETA_ODD_IFF_UNIFORM_COFINAL_ARITHMETIC_SLOPES
    canonical_cost_pos

/-- Every actual adjacent witness necessarily has nonnested reduced
denominators; no separate arithmetic input supplies this side condition. -/
theorem CONJECTURE_ZETA_ODD_IFF_ADMISSIBLE_NONNESTED_PAIRS :
    CONJECTURE_ZETA_ODD ↔
      ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, 1 ≤ B → ∃ J n : ℕ,
        AdjacentCheck (OddZetaEulerHankel.hankelRoot k) B J n ∧
        ¬ (OddZetaEulerHankel.hankelRoot k J n).den ∣
          (OddZetaEulerHankel.hankelRoot k (J + 1) n).den := by
  constructor
  · intro h k hk B hB
    obtain ⟨J, n, hc⟩ := h k hk B hB
    exact ⟨J, n, hc,
      UniformAdjacentPrimitiveArithmetic.adjacentCheck_forces_denominator_not_dvd
        (OddZetaEulerHankel.hankelRoot k) B J n hB
        (canonical_cost_pos k hk J n) hc⟩
  · intro h k hk B hB
    obtain ⟨J, n, hc, _⟩ := h k hk B hB
    exact ⟨J, n, hc⟩

/-- This equivalence concerns the irrationality conclusion, not the stronger
canonical adjacent-admission conjecture. -/
theorem ALL_ODD_ZETA_IRRATIONAL_IFF_UNIFORM_FACTORIAL_SEPARATION :
    (∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k)) ↔
      ∀ k : ℕ, 1 ≤ k →
        FactorialSeparation.CofinalFactorialSeparation (oddZeta k) := by
  constructor
  · intro h k hk
    exact (FactorialSeparation.irrational_iff_cofinalFactorialSeparation
      (oddZeta k)).mp (h k hk)
  · intro h k hk
    exact (FactorialSeparation.irrational_iff_cofinalFactorialSeparation
      (oddZeta k)).mpr (h k hk)

theorem CONJECTURE_ZETA_ODD_IMPLIES_UNIFORM_FACTORIAL_SEPARATION
    (h : CONJECTURE_ZETA_ODD) :
    ∀ k : ℕ, 1 ≤ k →
      FactorialSeparation.CofinalFactorialSeparation (oddZeta k) :=
  ALL_ODD_ZETA_IRRATIONAL_IFF_UNIFORM_FACTORIAL_SEPARATION.mp
    (CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL h)

theorem CONJECTURE_ZETA_ODD_IMPLIES_ZETA7_CARRY
    (h : CONJECTURE_ZETA_ODD) : Zeta7CarryWitness.CofinalCarryCertificate :=
  Zeta7CarryEquivalence.ZETA7_CARRY_IFF.mpr
    (CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL h 3 (by omega))

theorem CONJECTURE_ZETA_ODD_IMPLIES_ZETA7_WINDOW_ESCAPE
    (h : CONJECTURE_ZETA_ODD) : Zeta7CarryWindow.CofinalWindowEscapeCertificate :=
  Zeta7CarryEquivalence.ZETA7_WINDOW_ESCAPE_IFF.mpr
    (CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL h 3 (by omega))

theorem CONJECTURE_ZETA_ODD_IMPLIES_ZETA7_DIAGONAL_CERTIFICATE
    (h : CONJECTURE_ZETA_ODD) : Zeta7DiagonalEuler.DiagonalEulerCertificate :=
  Zeta7DiagonalEquivalence.ZETA7_DIAGONAL_EULER_IFF.mpr
    (CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL h 3 (by omega))

/-- A phase package is retained because it binds the actual finite residue
checker to its selected prime and rounding sequence. -/
theorem CONJECTURE_ZETA_ODD_IMPLIES_ZETA7_RESIDUE_CERTIFICATE
    (h : CONJECTURE_ZETA_ODD) (P : PhaseData 3) :
    Zeta7DirectCofinal.CofinalResidueCheck P :=
  (Zeta7ResidueEquivalence.ZETA7_RESIDUE_COFINAL_IFF P).mpr
    (CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL h 3 (by omega))

theorem CONJECTURE_ZETA_ODD_IMPLIES_ZETA7_SQUARE_RESIDUE_CERTIFICATE
    (h : CONJECTURE_ZETA_ODD) (P : PhaseData 3) :
    Zeta7ResidueEquivalence.CofinalSquareResidueCheck P :=
  (Zeta7ResidueEquivalence.ZETA7_SQUARE_RESIDUE_COFINAL_IFF P).mpr
    (CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL h 3 (by omega))

/-- The QQRH attachment contains two independent assertions. The constructed
analytic structure removes only the old cost-positivity argument. -/
theorem UNIFORM_QQRH_CERTIFIED_ADMISSION_IFF_CONJECTURE_AND_ALL_SLOPE_QQRH :
    (∀ k : ℕ, 1 ≤ k →
      QQRHCertifiedAdmission (OddZetaEulerHankel.hankelRoot k)) ↔
      CONJECTURE_ZETA_ODD ∧ LanglandsAssembly.AllSlopeQQRH :=
  ConjectureZetaOddConsequences.UNIFORM_QQRH_CERTIFIED_ADMISSION_IFF_CONJECTURE_AND_ALL_SLOPE_QQRH
    canonical_cost_pos

theorem ALL_ODD_ZETA_IRRATIONAL_AND_ALL_SLOPE_QQRH_OF_CONJECTURE_AND_SAMPLING
    (h : CONJECTURE_ZETA_ODD)
    (hq : NativeQQRHOnArithmeticSlopes Zeta7EulerHankel.hankelRoot) :
    (∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k)) ∧ LanglandsAssembly.AllSlopeQQRH :=
  ⟨CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL h,
    ConjectureZetaOddConsequences.ALL_SLOPE_QQRH_OF_CONJECTURE_ZETA_ODD_AND_ZETA7_SAMPLING
      h hq⟩

end AttackOnZeta.ConjectureZetaOddProjectAttachments
