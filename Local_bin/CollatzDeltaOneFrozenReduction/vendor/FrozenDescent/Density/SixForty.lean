/- Adapted from Level.Descent.Density.SixForty by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Read

/-! The terminal ballot calculation. -/

@[expose] public section
namespace CollatzLocal.Descent

theorem strict_640 :
    2 * stock 27 43 640 * 10 ^ 14 ≤ 1298 * (2 * 27 - 43) * 2 ^ 640 := by
  rw [stock_eq (C := 2 ^ 652 - 1) (by decide) (by decide +kernel)]
  decide +kernel

end CollatzLocal.Descent
end
