/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.CanonicalCharacteristicGrowthData
import RiemannHypothesis.Xi.CanonicalQuotientLogNormGrowth

open Filter Set
open ValueDistribution

namespace OverflowResidueRH

/-- Backlund--Turing zero counting plus the two characteristic estimates. -/
theorem
    riemannHypothesis_iff_lagarias_of_backlundTuring_and_characteristicGrowth
    (Hcount : EntireXiPullbackCanonicalBacklundTuringHeightCountData)
    (hxi : HasSubquadraticCharacteristicGrowthAtInfinity EntireXiPullback)
    (hproduct : HasSubquadraticCharacteristicGrowthAtInfinity
      entireXiPullbackCanonicalProduct) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_canonicalCharacteristicGrowthData
    { zeroDistribution := Hcount.toCanonicalZeroDistribution
      xi_characteristic_subquadratic := hxi
      canonicalProduct_characteristic_subquadratic := hproduct }

/-- Backlund--Turing zero counting, the classical pointwise xi upper-growth
bound, and canonical-product characteristic growth imply the strict Lagarias
equivalence. -/
theorem
    riemannHypothesis_iff_lagarias_of_backlundTuring_xiLogNorm_productCharacteristic
    (Hcount : EntireXiPullbackCanonicalBacklundTuringHeightCountData)
    (hxi : HasSubquadraticLogNormGrowthAtInfinity EntireXiPullback)
    (hproduct : HasSubquadraticCharacteristicGrowthAtInfinity
      entireXiPullbackCanonicalProduct) :
    RiemannHypothesis ↔ EntireXi.LagariasPositivity :=
  riemannHypothesis_iff_entireXi_lagariasPositivity_of_canonicalQuotientLogNormGrowthData
    (.of_xiLogNorm_and_productCharacteristic
      Hcount.toCanonicalZeroDistribution hxi hproduct)

end OverflowResidueRH
