import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Real.Irrational

/-!
Zeta 3: elementary (rational-series) entry point.
Requires Mathlib only. The irrationality proof is in Certified.lean,
which imports the independently proved Beukers/Apéry formalization.
-/

noncomputable section
namespace Zeta3Anchor

/-- Our canonical REAL anchor; no arbitrary new constant or hypothesis. -/
def zetaThree : ℝ :=
  ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3

/-- Elementary series identification, by definition. -/
theorem ZETA3_SERIES_IDENTIFIED :
    zetaThree = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 := rfl

end Zeta3Anchor
