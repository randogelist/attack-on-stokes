import Zeta7Spine.CanonicalNormalization
import Zeta7Spine.AffineMomentDeterminant

/-!
The two exact finite moment aliases extracted from NormalizedCofinalBridge.
No zeta value or legacy square-budget endpoint is needed to define them.
Prepared source only.
-/
set_option autoImplicit false
noncomputable section
open Polynomial

namespace Zeta7Spine.SeriesIsolation.Moment

/-- The finite moment determinant normalized by its absolute leading coefficient. -/
abbrev normalizedMoment {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ) : ℚ[X] :=
  CanonicalNormalization.positiveNormalize
    (AffineMomentDeterminant.momentDeterminant W poles)

/-- The integer polynomial obtained by clearing the exact canonical denominator. -/
abbrev clearedMoment {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ) : ℤ[X] :=
  CanonicalNormalization.integerPolynomial (normalizedMoment W poles)

end Zeta7Spine.SeriesIsolation.Moment
