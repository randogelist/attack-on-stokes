namespace QFA.Energy.SquareBalance

universe u

variable {R : Type u} [Lean.Grind.CommRing R]

/-- Leibniz's two diagonal terms combine at twice the decay coefficient. -/
theorem derivative (rate value loss : R) :
    -(rate * loss) * value + value * -(rate * loss) = -(2 * rate) * (value * loss) := by
  grind only

/-- Recover the integrated work before division, including at a zero rate. -/
theorem integrated (rate work start finish : R)
    (balance : -(2 * rate) * work = finish * finish - start * start) :
    work * (2 * rate) = start ^ 2 - finish ^ 2 := by
  grind only

end QFA.Energy.SquareBalance
