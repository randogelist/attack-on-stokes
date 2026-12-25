import CHEBYSHEV_LUCAS_LEHMER.MO428490_Prelean_FrobeniusSplit
import CHEBYSHEV_LUCAS_LEHMER.MO428490_Prelean_FrobeniusNonsplit
import CHEBYSHEV_LUCAS_LEHMER.MO428490_Prelean_Legendre

/-!
MO-428490 exact prime-local order bound, indexed by the Legendre character.
This is a source candidate, not compiled by Leaner-04.
-/

namespace OMA.MO428490_Prelean_OrderByCharacter

variable {q : ℕ} [Fact q.Prime] [NeZero (2 : ZMod q)]

open OMA.MO428490_Prelean_QuadraticUnit
open OMA.MO428490_Prelean_FrobeniusSplit
open OMA.MO428490_Prelean_FrobeniusNonsplit
open OMA.MO428490_Prelean_Legendre

/-- The Legendre +1 branch forces the trace-unit order to divide q−1;
the −1 branch forces it to divide q+1. -/
theorem traceUnit_order_legendre_cases
    (a : ℤ) (hD : (a : ZMod q)^2 - 4 ≠ 0) :
    (legendreSym q (a^2 - 4) = 1 ∧
      orderOf (traceUnit (K := ZMod q) (a : ZMod q)) ∣ q - 1) ∨
    (legendreSym q (a^2 - 4) = -1 ∧
      orderOf (traceUnit (K := ZMod q) (a : ZMod q)) ∣ q + 1) := by
  rcases discriminant_legendre_cases (q := q) a hD with hplus | hminus
  · left
    refine ⟨hplus, ?_⟩
    simpa only [ZMod.card] using
      (traceUnit_order_dvd_card_sub_one_of_isSquare
        (c := (a : ZMod q))
        ((discriminant_legendre_eq_one_iff_isSquare (q := q) a hD).mp hplus))
  · right
    refine ⟨hminus, ?_⟩
    simpa only [ZMod.card] using
      (traceUnit_order_dvd_card_add_one_of_nonsquare
        (c := (a : ZMod q))
        ((discriminant_legendre_eq_neg_one_iff_not_isSquare (q := q) a).mp hminus))

end OMA.MO428490_Prelean_OrderByCharacter
