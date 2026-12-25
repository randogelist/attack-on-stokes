import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.ZMod.Basic

/-!
MO-428490 Legendre/discriminant pre-Lean bridge.
This file records the exact native square/nonsquare equivalence for
D = a^2 - 4 in ZMod q. It is source preparation only; it has not been
compiled by Leaner-04.
-/

namespace OMA.MO428490_Prelean_Legendre

variable {q : ℕ} [Fact q.Prime]

/-- The +1 Legendre branch is exactly the square-discriminant branch. -/
theorem discriminant_legendre_eq_one_iff_isSquare
    (a : ℤ) (hD : (a : ZMod q)^2 - 4 ≠ 0) :
    legendreSym q (a^2 - 4) = 1 ↔
      IsSquare ((a : ZMod q)^2 - 4) := by
  have hD' : (a ^ 2 - 4 : ZMod q) ≠ 0 := by
    simpa [Int.cast_sub, Int.cast_pow] using hD
  simpa [Int.cast_sub, Int.cast_pow] using
    (legendreSym.eq_one_iff (p := q) (a := a ^ 2 - 4) hD')

/-- The -1 Legendre branch is exactly the nonsquare-discriminant branch. -/
theorem discriminant_legendre_eq_neg_one_iff_not_isSquare
    (a : ℤ) :
    legendreSym q (a^2 - 4) = -1 ↔
      ¬ IsSquare ((a : ZMod q)^2 - 4) := by
  simpa [Int.cast_sub, Int.cast_pow] using
    (legendreSym.eq_neg_one_iff (p := q) (a := a^2 - 4))

/-- If the discriminant is nonzero, its Legendre symbol has exactly
the square or nonsquare branch. -/
theorem discriminant_legendre_cases
    (a : ℤ) (hD : (a : ZMod q)^2 - 4 ≠ 0) :
    legendreSym q (a^2 - 4) = 1 ∨
      legendreSym q (a^2 - 4) = -1 := by
  exact legendreSym.eq_one_or_neg_one (p := q)
    (a := a^2 - 4) (by simpa [Int.cast_sub, Int.cast_pow] using hD)

end OMA.MO428490_Prelean_Legendre
