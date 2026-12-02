/-
Copyright (c) 2026 Tristen Harr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristen Harr
-/
import RiemannHypothesis.Xi.ZetaZeroBridge
import RiemannHypothesis.Xi.SignTargets

namespace OverflowResidueRH

/-- The repository's remaining left-half-plane logarithmic-derivative sign
condition implies Mathlib's literal `RiemannHypothesis`.  All regularity,
Schwarz-reflection, nontriviality, exceptional-point, and zero-correspondence
obligations have been discharged; `h_sign` is the only hypothesis. -/
theorem riemannHypothesis_of_entireXi_leftHalfPlaneLogDerivSign
    (h_sign : EntireXi.leftHalfPlaneLogDerivSign) :
    RiemannHypothesis :=
  riemannHypothesis_iff_entireXiPullback_zeros_real.mpr
    (EntireXiPullback.zeros_real_of_sign h_sign)

end OverflowResidueRH
