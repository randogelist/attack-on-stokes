import KTheta6N.Spine.P5Rates

/-!
Candidate specialization of the audited uniform deficit bounds to the
actual frozen middle-prime profile. The offset hypothesis is explicit and
the link to the prime sum remains unproved. This file has not been compiled.
-/

namespace KTheta.Phase6.Rates

/-- Each nonzero class has the ordinary spacing-two deficit bound whenever
its frozen offset is at most 3671. -/
theorem ordinary_frozen_deficit_le (n p c : ℕ) (hc : c ≠ 0)
    (hd : Normalization.Profile.middleOffset n p c ≤ 3671) :
    Normalization.Profile.middleDeficit n p c ≤ 4000000 := by
  have h := Phase5.Rates.ordinary_deficit_uniform
    (Normalization.Profile.middleOffset n p c) hd
  have hnum (d : ℤ) : d + 2 - 1 = d + 1 := by ring
  simpa [Normalization.Profile.middleDeficit,
    Normalization.Profile.middleSlotCount, Normalization.Profile.classScale,
    hc, hnum] using h

/-- The zero class uses spacing four and has the same cap under the
corresponding offset bound. -/
theorem zero_frozen_deficit_le (n p : ℕ)
    (hd : Normalization.Profile.middleOffset n p 0 ≤ 3671) :
    Normalization.Profile.middleDeficit n p 0 ≤ 4000000 := by
  have h := Phase5.Rates.zero_deficit_uniform
    (Normalization.Profile.middleOffset n p 0) hd
  have hnum (d : ℤ) : d + 4 - 1 = d + 3 := by ring
  simpa [Normalization.Profile.middleDeficit,
    Normalization.Profile.middleSlotCount, Normalization.Profile.classScale,
    hnum] using h

/-- One statement uniformly covers both the ordinary and zero class. -/
theorem frozen_deficit_le (n p c : ℕ)
    (hd : Normalization.Profile.middleOffset n p c ≤ 3671) :
    Normalization.Profile.middleDeficit n p c ≤ 4000000 := by
  by_cases hc : c = 0
  · subst c
    exact zero_frozen_deficit_le n p hd
  · exact ordinary_frozen_deficit_le n p c hc hd

end KTheta.Phase6.Rates
