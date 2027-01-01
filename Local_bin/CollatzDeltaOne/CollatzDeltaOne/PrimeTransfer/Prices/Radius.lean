import CollatzDeltaOne.PrimeTransfer.Prices.Endpoint

/-!
Enclose the scaled radius product between two consecutive integers
before raising it to the 583rd power. Both integers give the same
ceiling for the thousandth root. Only natural powers are evaluated.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def radiusCore : ℝ :=
  ((3:ℝ)^20410 * 49153^5) / (2^32000 * 7200^3 * 6200^2)

private theorem ratio_integers :
    (24317384454069520111410202217985909316423400560376106411748831948574806088245933854985475818997572255202980134 : ℕ) *
      (2^32000 * 7200^3 * 6200^2) ≤ 3^20410 * 49153^5 ∧
    (3:ℕ)^20410 * 49153^5 ≤
      24317384454069520111410202217985909316423400560376106411748831948574806088245933854985475818997572255202980135 *
      (2^32000 * 7200^3 * 6200^2) := by
  decide +kernel

private theorem root_integers :
    (5915473728652109405948633235618226092126360718060052093253596539 : ℕ)^1000 <
      24317384454069520111410202217985909316423400560376106411748831948574806088245933854985475818997572255202980134^583 ∧
    (24317384454069520111410202217985909316423400560376106411748831948574806088245933854985475818997572255202980135 : ℕ)^583 ≤
      5915473728652109405948633235618226092126360718060052093253596540^1000 := by
  decide +kernel

/-- The two endpoints differ by exactly one, certifying the rounding. -/
theorem radius_bracket :
    (5915473728652109405948633235618226092126360718060052093253596539 : ℝ)^1000 < radiusCore^583 ∧
    radiusCore^583 ≤ (5915473728652109405948633235618226092126360718060052093253596540 : ℝ)^1000 := by
  have ha : (24317384454069520111410202217985909316423400560376106411748831948574806088245933854985475818997572255202980134 : ℝ)
      ≤ radiusCore := by
    rw [radiusCore, le_div_iff₀ (by positivity)]
    exact_mod_cast ratio_integers.1
  have hb : radiusCore ≤
      (24317384454069520111410202217985909316423400560376106411748831948574806088245933854985475818997572255202980135 : ℝ) := by
    rw [radiusCore, div_le_iff₀ (by positivity)]
    exact_mod_cast ratio_integers.2
  constructor
  · refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) ha 583)
    exact_mod_cast root_integers.1
  · refine (pow_le_pow_left₀ (by unfold radiusCore; positivity) hb 583).trans ?_
    exact_mod_cast root_integers.2

theorem radius_upper {x : ℝ} (h : x^1000 ≤ radiusCore^583) :
    x ≤ 5915473728652109405948633235618226092126360718060052093253596540 := by
  by_cases hx : 0 ≤ x
  · exact (pow_le_pow_iff_left₀ hx
      (by positivity : (0:ℝ) ≤ 5915473728652109405948633235618226092126360718060052093253596540)
      (by decide : (1000:ℕ) ≠ 0)).mp (h.trans radius_bracket.2)
  · exact (lt_of_not_ge hx).le.trans (by positivity)

#print axioms radius_upper

end CollatzDeltaOne.PrimeTransfer.Prices
end
