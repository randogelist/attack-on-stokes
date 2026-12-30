import CollatzDeltaOne.Positive.Spine.Step

namespace CollatzDeltaOne.Positive
open Filter Finset

theorem main (G : ℕ → ℕ → ℝ)
    (hp : ∀ n a y : ℕ, y % 3^(clock n) = a % 3^(clock n) → G n a = G n y)
    (hm : ∀ n : ℕ, (3:ℝ)^(clock n) / 2 ≤ ∑ y ∈ range (3^(clock n)), G n y)
    (hu : ∀ n y : ℕ, 0 < y → G n y ≤ Inverse.atNode (clock n) y)
    (hd : ∀ᶠ n in atTop, ∀ y : ℕ, G n y - G (n+1) y ≤ allowance n) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY :=
  of_steps G hp hm hu hd

end CollatzDeltaOne.Positive
