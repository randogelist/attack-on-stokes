import OddZetaConditional.UniformAdjacentSaturation
import OddZetaConditional.Zeta7EulerStructuralClosure

/-!
# Actual zeta(7) attachment of the uniform adjacent certificate receiver

PREPARED_SOURCE: static inspection only; this module has not been executed.
Existing declarations were read at attack-on-stokes commit
6fc1f88596335383180a6a02d06c9a41c681fcca.

The existing actual Euler moment and variational constructions supply
positivity and half-contraction. The exact reciprocal Gram identity turns
the generic previous-error admission into the condition below. Arithmetic
admission remains an ordinary hypothesis; no new research axiom is added.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.Zeta7UniformGramAttachment

open Zeta7EulerHankel Zeta7EulerVariationalConstruction
open Zeta7EulerMomentConstruction Zeta7EulerStructuralClosure

theorem ZETA7_POSITIVE_ERRORS :
    UniformAdjacentAdmission.PositiveErrors (oddZeta 3) hankelRoot := by
  intro J m
  change 0 < Zeta7EulerHankel.rootError J m
  exact ZETA7_EULER_HANKEL_STRICT_POSITIVE_ERROR J m

theorem ZETA7_HALF_CONTRACTION :
    UniformAdjacentAdmission.HalfContraction (oddZeta 3) hankelRoot := by
  intro J m
  change Zeta7EulerHankel.rootError (J + 1) m ≤
    Zeta7EulerHankel.rootError J m / 2
  exact Zeta7EulerAdjacent.rootError_half_contraction
    ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION
    ZETA7_EULER_HANKEL_VARIATIONAL J m

/-- The existing rational admission is definitionally the generic one
specialized to the actual zeta(7) Euler--Hankel roots. -/
theorem adjacentAdmission_iff_generic :
    Zeta7EulerAdjacent.AdjacentAdmission ↔
      UniformAdjacentAdmission.AdjacentAdmission hankelRoot := by
  rfl

/-- Cofinal domination of the advanced reduced denominator by the previous
inverse Gram mass. No change of denominator between adjacent roots occurs. -/
def PreviousGramAdmission : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ J m : ℕ,
    (B : ℝ) * ((hankelRoot (J + 1) m).den : ℝ) *
      (1 / gramInverseMass J m) < 1

theorem previousErrorAdmission_iff_previousGramAdmission :
    UniformAdjacentAdmission.PreviousErrorAdmission (oddZeta 3) hankelRoot ↔
      PreviousGramAdmission := by
  constructor
  · intro h B hB
    obtain ⟨J, m, hsmall⟩ := h B hB
    refine ⟨J, m, ?_⟩
    change (B : ℝ) * ((hankelRoot (J + 1) m).den : ℝ) *
      Zeta7EulerHankel.rootError J m < 1 at hsmall
    rw [ZETA7_EULER_HANKEL_ERROR_RECIPROCAL J m] at hsmall
    exact hsmall
  · intro h B hB
    obtain ⟨J, m, hsmall⟩ := h B hB
    refine ⟨J, m, ?_⟩
    change (B : ℝ) * ((hankelRoot (J + 1) m).den : ℝ) *
      Zeta7EulerHankel.rootError J m < 1
    rw [ZETA7_EULER_HANKEL_ERROR_RECIPROCAL J m]
    exact hsmall

/-- A precise equivalence of two sufficient arithmetic admissions for the
same actual root family. This is not an equivalence with irrationality. -/
theorem ZETA7_ADJACENT_ADMISSION_IFF_PREVIOUS_GRAM_ADMISSION :
    Zeta7EulerAdjacent.AdjacentAdmission ↔ PreviousGramAdmission :=
  adjacentAdmission_iff_generic.trans
    ((UniformAdjacentAdmission.ADJACENT_ADMISSION_IFF_PREVIOUS_ERROR_ADMISSION
      (oddZeta 3) hankelRoot ZETA7_POSITIVE_ERRORS ZETA7_HALF_CONTRACTION).trans
      previousErrorAdmission_iff_previousGramAdmission)

/-- Reuse the existing one-input receiver after the concrete Gram attachment. -/
theorem ZETA7_IRRATIONAL_OF_PREVIOUS_GRAM_ADMISSION
    (h : PreviousGramAdmission) : Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_ADJACENT_ADMISSION
    (ZETA7_ADJACENT_ADMISSION_IFF_PREVIOUS_GRAM_ADMISSION.mpr h)

/-- The actual adjacent admission is exactly the integer cross-numerator
condition for successive reduced Euler--Hankel roots. -/
theorem ZETA7_ADJACENT_ADMISSION_IFF_CROSS_ADMISSION :
    Zeta7EulerAdjacent.AdjacentAdmission ↔
      UniformAdjacentSaturation.CrossAdmission hankelRoot :=
  adjacentAdmission_iff_generic.trans
    (UniformAdjacentSaturation.ADJACENT_ADMISSION_IFF_CROSS_ADMISSION hankelRoot)

/-- Scalar-score saturation for the same actual rational family. This
declaration does not assert an additional matrix realization of the score. -/
theorem ZETA7_ADJACENT_ADMISSION_IFF_SCORE_SATURATION :
    Zeta7EulerAdjacent.AdjacentAdmission ↔
      UniformAdjacentSaturation.ScoreSaturation hankelRoot :=
  adjacentAdmission_iff_generic.trans
    (UniformAdjacentSaturation.ADJACENT_ADMISSION_IFF_SCORE_SATURATION
      hankelRoot (fun J m =>
        (UniformAdjacentSaturation.cost_pos (oddZeta 3) hankelRoot
          ZETA7_POSITIVE_ERRORS ZETA7_HALF_CONTRACTION J m).le))

theorem ZETA7_PREVIOUS_GRAM_ADMISSION_IFF_SCORE_SATURATION :
    PreviousGramAdmission ↔ UniformAdjacentSaturation.ScoreSaturation hankelRoot :=
  ZETA7_ADJACENT_ADMISSION_IFF_PREVIOUS_GRAM_ADMISSION.symm.trans
    ZETA7_ADJACENT_ADMISSION_IFF_SCORE_SATURATION

theorem ZETA7_IRRATIONAL_OF_SCORE_SATURATION
    (h : UniformAdjacentSaturation.ScoreSaturation hankelRoot) :
    Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_ADJACENT_ADMISSION
    (ZETA7_ADJACENT_ADMISSION_IFF_SCORE_SATURATION.mpr h)

theorem ZETA7_IRRATIONAL_OF_CROSS_ADMISSION
    (h : UniformAdjacentSaturation.CrossAdmission hankelRoot) :
    Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_ADJACENT_ADMISSION
    (ZETA7_ADJACENT_ADMISSION_IFF_CROSS_ADMISSION.mpr h)

end AttackOnZeta.Zeta7UniformGramAttachment
