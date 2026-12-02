/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.CanonicalQuotientGrowthData
import RiemannHypothesis.Reduction.BacklundCanonicalDivisor

namespace OverflowResidueRH

/-- A Backlund--Turing count plus any explicitly constructed quotient
logarithm and its visible growth estimate gives the witness-oriented data. -/
def
    EntireXiPullbackCanonicalExplicitQuotientLogGrowthData.of_backlundTuringHeightCount
    (Hcount : EntireXiPullbackCanonicalBacklundTuringHeightCountData)
    (h : ℂ → ℂ) (hdiff : Differentiable ℂ h)
    (hexp : ∀ z : ℂ,
      Complex.exp (h z) = entireXiPullbackCanonicalQuotient z)
    (hgrowth : HasSubquadraticNormGrowth h) :
    EntireXiPullbackCanonicalExplicitQuotientLogGrowthData where
  zeroDistribution := Hcount.toCanonicalZeroDistribution
  quotientLog := h
  quotientLog_differentiable := hdiff
  exp_quotientLog_eq := hexp
  quotientLog_subquadratic := hgrowth

/-- The canonical Backlund--Turing height-count package supplies the divisor
field.  The subquadratic bound on the fixed quotient logarithm remains visible
as the one additional analytic argument. -/
noncomputable def
    EntireXiPullbackCanonicalQuotientGrowthData.of_backlundTuringHeightCount
    (Hcount : EntireXiPullbackCanonicalBacklundTuringHeightCountData)
    (hgrowth : HasSubquadraticNormGrowth
      (entireXiPullbackCanonicalQuotientLog
        Hcount.toCanonicalZeroDistribution)) :
    EntireXiPullbackCanonicalQuotientGrowthData where
  zeroDistribution := Hcount.toCanonicalZeroDistribution
  quotientLog_subquadratic := hgrowth

/-- Explicit Backlund--Turing capstone.  A logarithmic bound for the exact
canonical height count provides inverse-square divisor distribution; after
that reduction, the only remaining analytic hypothesis is subquadratic growth
of the automatically constructed quotient logarithm. -/
theorem
    riemannHypothesis_iff_entireXi_lagariasPositivity_of_backlundTuring_and_quotientLogGrowth
    (Hcount : EntireXiPullbackCanonicalBacklundTuringHeightCountData)
    (hgrowth : HasSubquadraticNormGrowth
      (entireXiPullbackCanonicalQuotientLog
        Hcount.toCanonicalZeroDistribution)) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_canonicalQuotientGrowthData
    (EntireXiPullbackCanonicalQuotientGrowthData.of_backlundTuringHeightCount
      Hcount hgrowth)

/-- Witness-oriented Backlund--Turing capstone.  This version accepts a
naturally constructed entire logarithm directly, so no growth transfer to a
`Classical.choose` representative is required. -/
theorem
    riemannHypothesis_iff_entireXi_lagariasPositivity_of_backlundTuring_explicitLogGrowth
    (Hcount : EntireXiPullbackCanonicalBacklundTuringHeightCountData)
    (h : ℂ → ℂ) (hdiff : Differentiable ℂ h)
    (hexp : ∀ z : ℂ,
      Complex.exp (h z) = entireXiPullbackCanonicalQuotient z)
    (hgrowth : HasSubquadraticNormGrowth h) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_explicitCanonicalQuotientLogGrowthData
    (EntireXiPullbackCanonicalExplicitQuotientLogGrowthData.of_backlundTuringHeightCount
      Hcount h hdiff hexp hgrowth)

end OverflowResidueRH
