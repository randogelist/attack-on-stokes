-- Modified for the r7 source package. The module path and internal imports
-- use R7Descent in place of Level.Descent. The declarations are unchanged.
module

public import R7Descent.Density.Read

/-! The terminal ballot calculation. -/

@[expose] public section
namespace CollatzLocal.Descent

theorem strict_640 :
    2 * stock 27 43 640 * 10 ^ 14 ≤ 1298 * (2 * 27 - 43) * 2 ^ 640 := by
  rw [stock_eq (C := 2 ^ 652 - 1) (by decide) (by decide +kernel)]
  decide +kernel

end CollatzLocal.Descent
end
