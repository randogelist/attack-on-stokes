namespace SingularClosure.IntegratingFactor

universe u

open Lean.Grind

/-- Factor the product rule when the multiplier has derivative
`weight * (-coefficient)`. -/
theorem derivative {R : Type u} [CommRing R]
    (rate energy coefficient weight : R) :
    rate * weight + energy * (weight * (-coefficient)) =
      (rate - coefficient * energy) * weight := by
  rw [Ring.mul_neg, Ring.mul_neg, AddCommGroup.sub_eq_add_neg, Semiring.right_distrib,
    Ring.neg_mul, ← Semiring.mul_assoc energy weight coefficient,
    CommSemiring.mul_comm _ coefficient, ← Semiring.mul_assoc]

/-- A nonnegative weighted dissipation correction preserves the sign of
the integrating-factor derivative for the accumulated energy. -/
theorem corrected_rate_nonpos {R : Type u} [CommRing R]
    [LE R] [Std.IsPreorder R] [OrderedAdd R]
    {rate energy correction coefficient : R}
    (hRate : rate ≤ coefficient * energy) (hCorr : 0 ≤ coefficient * correction) :
    rate - coefficient * (energy + correction) ≤ 0 := by
  have split : coefficient * (energy + correction) =
      coefficient * energy + coefficient * correction :=
    Semiring.left_distrib ..
  have hsum := OrderedAdd.add_le_add hRate hCorr
  rw [AddCommMonoid.add_zero] at hsum
  have hsub := OrderedAdd.add_le_left hsum
    (-(coefficient * energy + coefficient * correction))
  rw [AddCommGroup.add_neg_cancel] at hsub
  rw [split, AddCommGroup.sub_eq_add_neg]
  exact hsub

end SingularClosure.IntegratingFactor
