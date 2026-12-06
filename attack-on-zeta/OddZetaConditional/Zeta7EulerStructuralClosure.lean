import OddZetaConditional.Zeta7EulerVariationalConstruction
import OddZetaConditional.Zeta7EulerAdjacent

/-!
# Structural closure of the Euler--Hankel adjacent-root route

Both the actual positive moment model and determinant/variational model
are constructed. The adjacent-root enclosure therefore has no research
input. Irrationality is received from the single remaining, sufficient
AdjacentAdmission arithmetic hypothesis.

The original Chebyshev route remains available with its two separate
trial and arithmetic inputs. No arithmetic admission is proved here.
PREPARED_SOURCE: matching native work evidence is recorded separately.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7EulerStructuralClosure

open Zeta7EulerHankel Zeta7EulerAdjacent Zeta7EulerVariationalConstruction
open Zeta7EulerMomentConstruction

theorem ZETA7_EULER_HANKEL_SLOPE_POSITIVE (J m : ℕ) :
    0 < pencilSlope J m :=
  ZETA7_EULER_HANKEL_VARIATIONAL.slope_pos J m

theorem ZETA7_EULER_HANKEL_ROOT_IDENTITY (J m : ℕ) :
    pencilDet J m (hankelRoot J m) = 0 :=
  hankelRoot_is_root ZETA7_EULER_HANKEL_VARIATIONAL J m

theorem ZETA7_EULER_HANKEL_STRICT_POSITIVE_ERROR (J m : ℕ) :
    0 < rootError J m :=
  ZETA7_EULER_HANKEL_VARIATIONAL.error_pos J m

theorem ZETA7_EULER_HANKEL_ERROR_RECIPROCAL (J m : ℕ) :
    rootError J m = 1 / gramInverseMass J m :=
  rootError_eq_reciprocal ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION J m

theorem ZETA7_EULER_ADJACENT_APPROXIMATION : AdjacentApproximation :=
  adjacentApproximation_of_models ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION
    ZETA7_EULER_HANKEL_VARIATIONAL

theorem ZETA7_EULER_ADJACENT_GAP_POSITIVE (J m : ℕ) :
    0 < adjacentGap J m :=
  adjacentGap_pos ZETA7_EULER_ADJACENT_APPROXIMATION J m

/-- The actual adjacent rational roots now give an unconditional enclosure. -/
theorem ZETA7_EULER_ADJACENT_ENCLOSURE (J m : ℕ) :
    (hankelRoot (J + 1) m : ℝ) < oddZeta 3 ∧
      oddZeta 3 ≤ 2 * (hankelRoot (J + 1) m : ℝ) -
        (hankelRoot J m : ℝ) :=
  ZETA7_ADJACENT_HANKEL_ENCLOSURE ZETA7_EULER_MOMENT_TO_VARIATIONAL J m

/-- Soundness of each finite rational certificate, with no structural input. -/
theorem ZETA7_EULER_ADJACENT_FINITE_DENOMINATOR_EXCLUSION
    (B J m : ℕ) (hc : AdjacentCheck B J m) :
    ∀ q : ℚ, q.den ≤ B → oddZeta 3 ≠ (q : ℝ) :=
  ZETA7_ADJACENT_FINITE_DENOMINATOR_EXCLUSION
    ZETA7_EULER_ADJACENT_APPROXIMATION B J m hc

/-- All structural inputs are supplied. This is the one remaining
sufficient arithmetic input for the adjacent-root route. -/
theorem ZETA7_IRRATIONAL_OF_ADJACENT_ADMISSION
    (A : AdjacentAdmission) : Irrational (oddZeta 3) :=
  ZETA7_EULER_ADJACENT_CONDITIONAL_IRRATIONALITY
    ZETA7_EULER_MOMENT_TO_VARIATIONAL A

/-- Preserve the original arithmetic route with its remaining two inputs. -/
theorem ZETA7_IRRATIONAL_OF_CHEBYSHEV_AND_DENOMINATOR_ADMISSION
    (C : MomentToChebyshevBridge) (A : DenominatorAdmission) :
    Irrational (oddZeta 3) :=
  ZETA7_EULER_HANKEL_THREE_INPUT_IRRATIONALITY
    ZETA7_EULER_MOMENT_TO_VARIATIONAL C A

end AttackOnZeta.Zeta7EulerStructuralClosure
