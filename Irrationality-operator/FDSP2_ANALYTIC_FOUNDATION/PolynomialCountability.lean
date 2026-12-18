import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Data.Rat.Encodable

open Cardinal

namespace NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation

/-- All rational polynomial tests on countably many observation labels
form a countable type, even before restricting to finite subfamilies. -/
theorem rationalPolynomial_countable (ι : Type) [Countable ι] :
    Countable (MvPolynomial ι ℚ) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  have hQ : Cardinal.mk ℚ ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr inferInstance
  have hι : Cardinal.mk ι ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr inferInstance
  exact MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le hQ hι) le_rfl)

end NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation
