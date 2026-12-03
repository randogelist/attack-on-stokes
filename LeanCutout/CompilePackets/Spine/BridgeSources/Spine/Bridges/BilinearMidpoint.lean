namespace AttackOnStokes.Bridges.BilinearMidpoint

universe u₁ u₂

/-- The diagonal of a biadditive map has an exact midpoint difference.
Only the target must admit cancellation of doubling. -/
theorem diagonal_sub {X : Type u₁} {Y : Type u₂} [Lean.Grind.AddCommGroup X] [Lean.Grind.IntModule Y]
    (B : X → X → Y)
    (addLeft : ∀ a b t, B (a + b) t = B a t + B b t)
    (addRight : ∀ t a b, B t (a + b) = B t a + B t b)
    (cancelDouble : ∀ a b : Y, a + a = b + b → a = b)
    (u v z : X) (midpoint : z + z = u + v) :
    B z (u - v) + B (u - v) z = B u u - B v v := by
  have subLeft (a b t : X) : B (a - b) t = B a t - B b t := by
    have e := addLeft (a - b) b t
    rw [Lean.Grind.AddCommGroup.sub_add_cancel] at e
    grind only
  have subRight (t a b : X) : B t (a - b) = B t a - B t b := by
    have e := addRight t (a - b) b
    rw [Lean.Grind.AddCommGroup.sub_add_cancel] at e
    grind only
  apply cancelDouble
  calc
    _ = (B z (u - v) + B z (u - v)) + (B (u - v) z + B (u - v) z) := by grind only
    _ = B (z + z) (u - v) + B (u - v) (z + z) := by rw [addLeft, addRight (u - v)]
    _ = _ := by
      rw [midpoint]
      simp only [addLeft, addRight, subLeft, subRight]
      grind only

end AttackOnStokes.Bridges.BilinearMidpoint
