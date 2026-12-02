/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.StrictLagariasCriterion
import RiemannHypothesis.Xi.HadamardLogDerivativeData
import RiemannHypothesis.Xi.BacklundTuringBridge

namespace OverflowResidueRH

/-- The older natural-number-indexed exact factorization package supplies the
minimal logarithmic-derivative interface. -/
noncomputable def
    EntireXiPullbackExpAffineHadamardData.toHadamardLogDerivativeData
    (H : EntireXiPullbackExpAffineHadamardData) :
    EntireXiPullbackHadamardLogDerivativeData ℕ where
  originMultiplicity := H.originMultiplicity
  zeroLoc := H.zeroLoc
  zeroData := H.zeroData.toHadamardZeroInvSqSummability
  zeroLoc_is_zero := by
    intro i
    exact (H.zero_iff_origin_or_exists_zeroLoc (H.zeroLoc i)).mpr
      (Or.inr ⟨i, rfl⟩)
  b := H.b
  b_im := H.slope_real
  logDerivative_expansion := by
    intro z hz0 hzloc
    rw [H.factorization]
    rw [logDerivativeResponse_expAffineGenusOneProductWithOriginMultiplicity
      H.constant_ne_zero H.zeroData.toHadamardZeroInvSqSummability hz0 hzloc]
    rw [logDerivativeResponse_infiniteHadamardProduct_eq_tsum_nat
      H.zeroData.toHadamardZeroInvSqSummability hzloc]
  support_nonempty := Or.inr (inferInstance : Nonempty ℕ)

/-- Build the canonical logarithmic-derivative package from the exact
multiplicity-aware output expected of a Backlund--Turing zero-count theorem
and the still-separate punctured expansion.  Thus Backlund--Turing discharges
the inverse-square field, but does not manufacture the expansion. -/
noncomputable def
    EntireXiPullbackCanonicalHadamardLogDerivativeData.of_backlundTuringShellBound
    (Hcount : EntireXiPullbackBacklundTuringShellBound)
    (b : ℂ)
    (hexpansion :
      ∀ z : ℂ, z ≠ 0 →
        (∀ i : EntireXiPullbackZeroOccurrence,
          z ≠ entireXiPullbackZeroOccurrenceLoc i) →
        logDerivativeResponse EntireXiPullback z =
          (entireXiPullbackOriginMultiplicity : ℂ) / z + b +
            hadamardRegularizedLogDerivSeries
              entireXiPullbackZeroOccurrenceLoc z) :
    EntireXiPullbackCanonicalHadamardLogDerivativeData where
  zeroDistribution := Hcount.toCanonicalZeroDistribution
  b := b
  logDerivative_expansion := hexpansion

end OverflowResidueRH
