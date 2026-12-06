import OddZetaConditional.OddZetaEulerHankel
import OddZetaConditional.UniformAdjacentSaturation

/-!
# CONJECTURE_ZETA_ODD: frozen canonical arithmetic anchor

The user-selected anchor name denotes exactly uniform adjacent admission
for the literal odd-weight Euler--Hankel roots. The weight index is k >= 1,
the odd exponent is 2*k+1, the shift is J >= 0, and the degree index is
n >= 0, so the matrix dimension is n+1.

This is a transparent proposition, not an asserted inhabitant or research
axiom. It contains neither an arbitrary approximation-family parameter,
an irrationality conclusion, nor a QQRH/RH premise.

Positivity and half-contraction are separate structural providers. They
are not fields of the conjecture. The actual seventh-zeta specialization
is supplied by OddZetaEulerHankel.hankelRoot_three.

PREPARED_SOURCE: static inspection only, without Lean execution.
Source interfaces were read at attack-on-stokes commit
723b50b4f451cf3553de632146e42db9805cc158.
-/

set_option autoImplicit false

namespace AttackOnZeta

/-- Frozen anchor: every odd weight and positive denominator budget has
an adjacent certificate from the fixed canonical Euler--Hankel family. -/
def CONJECTURE_ZETA_ODD : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    UniformAdjacentAdmission.AdjacentAdmission
      (OddZetaEulerHankel.hankelRoot k)

namespace ConjectureZetaOdd

/-- The anchor expanded into its literal finite rational check. The
denominator belongs to the advanced root, at shift J+1. -/
theorem CONJECTURE_ZETA_ODD_IFF_EXPLICIT_ADJACENT_CHECKS :
    CONJECTURE_ZETA_ODD ↔
      ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, 1 ≤ B → ∃ J n : ℕ,
        (B : ℚ) *
          ((OddZetaEulerHankel.hankelRoot k (J + 1) n).den : ℚ) *
          (OddZetaEulerHankel.hankelRoot k (J + 1) n -
            OddZetaEulerHankel.hankelRoot k J n) < 1 := by
  rfl

/-- The existing structural receiver obligations for the whole canonical
family. These ordinary hypotheses are kept outside the conjecture. -/
structure StructuralProviders : Prop where
  positiveErrors : ∀ k : ℕ, 1 ≤ k →
    UniformAdjacentAdmission.PositiveErrors
      (oddZeta k) (OddZetaEulerHankel.hankelRoot k)
  halfContraction : ∀ k : ℕ, 1 ≤ k →
    UniformAdjacentAdmission.HalfContraction
      (oddZeta k) (OddZetaEulerHankel.hankelRoot k)

theorem StructuralProviders.cost_pos
    (S : StructuralProviders) (k : ℕ) (hk : 1 ≤ k) (J n : ℕ) :
    0 < UniformAdjacentSaturation.cost
      (OddZetaEulerHankel.hankelRoot k) J n :=
  UniformAdjacentSaturation.cost_pos (oddZeta k)
    (OddZetaEulerHankel.hankelRoot k)
    (S.positiveErrors k hk) (S.halfContraction k hk) J n

/-- Every fixed admissible odd weight inherits the exact same admission. -/
theorem admission_at_weight
    (h : CONJECTURE_ZETA_ODD) (k : ℕ) (hk : 1 ≤ k) :
    UniformAdjacentAdmission.AdjacentAdmission
      (OddZetaEulerHankel.hankelRoot k) :=
  h k hk

end ConjectureZetaOdd

end AttackOnZeta
