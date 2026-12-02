/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.CanonicalQuotientLogNormData
import RiemannHypothesis.Xi.CanonicalQuotientCriterion

namespace OverflowResidueRH

/-- Backlund--Turing plus the sharpened one-sided quotient bound. -/
theorem
    riemannHypothesis_iff_entireXi_lagariasPositivity_of_backlundTuring_and_quotientLogNormGrowth
    (Hcount : EntireXiPullbackCanonicalBacklundTuringHeightCountData)
    (hgrowth :
      HasSubquadraticLogNormGrowth entireXiPullbackCanonicalQuotient) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_canonicalQuotientLogNormGrowthData
    { zeroDistribution := Hcount.toCanonicalZeroDistribution
      quotient_logNorm_subquadratic := hgrowth }

/-- Backlund--Turing plus only the asymptotic logarithmic quotient estimate. -/
theorem
    riemannHypothesis_iff_lagarias_of_backlundTuring_and_quotientLogGrowthAtInfinity
    (Hcount : EntireXiPullbackCanonicalBacklundTuringHeightCountData)
    (hgrowth : HasSubquadraticLogNormGrowthAtInfinity
      entireXiPullbackCanonicalQuotient) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_canonicalQuotientLogNormGrowthData
    (.of_logNormGrowthAtInfinity
      Hcount.toCanonicalZeroDistribution hgrowth)

/-- Backlund--Turing plus a direct subquadratic maximum-modulus estimate. -/
theorem
    riemannHypothesis_iff_entireXi_lagariasPositivity_of_backlundTuring_and_quotientMaxGrowth
    (Hcount : EntireXiPullbackCanonicalBacklundTuringHeightCountData)
    (hgrowth :
      HasSubquadraticExponentialNormGrowth entireXiPullbackCanonicalQuotient) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_canonicalQuotientLogNormGrowthData
    (.of_exponentialNormGrowth Hcount.toCanonicalZeroDistribution hgrowth)

end OverflowResidueRH
