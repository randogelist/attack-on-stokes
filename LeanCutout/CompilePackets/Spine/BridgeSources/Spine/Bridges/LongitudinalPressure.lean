namespace AttackOnStokes.Bridges.LongitudinalPressure

universe u v
/-- Subtracting the tested longitudinal output is equivalent to adding the
negative contraction as a scalar pressure. The test and output normalizations
may differ, and the identity also holds when either vanishes. -/
theorem recover {R : Type u} {V : Type v} [Lean.Grind.CommRing R] [Lean.Grind.IntModule V]
    (scale : R → V → V) (neg_scale : ∀ a v, scale (-a) v = -(scale a v))
    (wave test output moment : R) (residual axis : V) :
    residual - scale (wave * (test * moment) * output) axis =
      residual + scale (wave * -(test * (output * moment))) axis := by
  have coeff : -(wave * (test * moment) * output) =
      wave * -(test * (output * moment)) := by grind only
  rw [Lean.Grind.AddCommGroup.sub_eq_add_neg, ← neg_scale, coeff]

end AttackOnStokes.Bridges.LongitudinalPressure
