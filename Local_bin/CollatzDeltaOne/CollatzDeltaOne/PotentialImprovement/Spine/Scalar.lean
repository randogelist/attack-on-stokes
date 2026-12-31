import Mathlib

namespace CollatzDeltaOne.PotentialImprovement

theorem rejectionCoefficient : (1087417292 : ℚ) / 10^10 < 108741731 / 10^9 := by norm_num

theorem integralImprovement : (363105905984828101108990523 : ℚ) / 10^24 < 363106041247661670699308642 / 10^24 := by norm_num

theorem densityConversion :
    (17809026522262862 : ℚ) * 363105905984828101108990523 ≤
    17809019888114386 * 363106041247661670699308642 := by norm_num

theorem rowGain : (5 : ℕ) * 100^165 < 101^165 := by norm_num

theorem slotGain : (5 : ℕ) * 19^32 < 20^32 := by norm_num

theorem openingGain : (1611088 : ℕ) = 1602896 + 4 * 2048 := by norm_num

theorem conditionalTransfer (δ L I₀ I₁ : ℚ)
    (hL : 0 ≤ L) (hI : 0 < I₀) (hδ : L * I₁ / I₀ ≤ δ)
    (h : I₀ ≤ I₁) : L ≤ δ := by
  have h' : L * I₀ ≤ L * I₁ := mul_le_mul_of_nonneg_left h hL
  exact le_trans ((le_div_iff₀ hI).2 h') hδ

end CollatzDeltaOne.PotentialImprovement
