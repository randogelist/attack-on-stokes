import CollatzDeltaOne.PotentialImprovement.Spine.Scalar

namespace CollatzDeltaOne.PotentialImprovement

theorem main :
    (1087417292 : ℚ) / 10^10 < 108741731 / 10^9 ∧
    (363105905984828101108990523 : ℚ) / 10^24 < 363106041247661670699308642 / 10^24 ∧
    (17809026522262862 : ℚ) * 363105905984828101108990523 ≤
      17809019888114386 * 363106041247661670699308642 ∧
    (5 : ℕ) * 100^165 < 101^165 ∧
    (5 : ℕ) * 19^32 < 20^32 :=
  ⟨rejectionCoefficient, integralImprovement, densityConversion, rowGain, slotGain⟩

end CollatzDeltaOne.PotentialImprovement
